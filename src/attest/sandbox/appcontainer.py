"""Windows AppContainer sandbox (no admin rights needed).

A process in an AppContainer:
* has no network access (we grant no capabilities);
* can open only files and folders whose ACL grants the container's SID (or
  ALL APPLICATION PACKAGES, e.g. C:\\Windows). The user's profile, and therefore
  the repository, is invisible unless explicitly granted;
* runs inside a Job object that kills it when Attest exits and caps its memory.

Attest grants read+execute on the Lean toolchain, the Attest Lean library and the
Python runtime, and read+write on one scratch directory per run. Nothing else.
"""

from __future__ import annotations

import ctypes
import json
import msvcrt
import os
import subprocess
import threading
import time
from ctypes import wintypes as wt
from pathlib import Path

PROFILE_NAME = "attest.sandbox.v1"
k32 = ctypes.WinDLL("kernel32", use_last_error=True)
adv = ctypes.WinDLL("advapi32", use_last_error=True)
uenv = ctypes.WinDLL("userenv", use_last_error=True)

EXTENDED_STARTUPINFO_PRESENT = 0x00080000
CREATE_UNICODE_ENVIRONMENT = 0x00000400
CREATE_NO_WINDOW = 0x08000000
CREATE_SUSPENDED = 0x00000004
STARTF_USESTDHANDLES = 0x00000100
PROC_THREAD_ATTRIBUTE_SECURITY_CAPABILITIES = 0x00020009
PROC_THREAD_ATTRIBUTE_HANDLE_LIST = 0x00020002
HANDLE_FLAG_INHERIT = 0x00000001
WAIT_TIMEOUT = 0x102
INFINITE = 0xFFFFFFFF
JobObjectExtendedLimitInformation = 9
JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE = 0x2000
JOB_OBJECT_LIMIT_PROCESS_MEMORY = 0x100


class SECURITY_ATTRIBUTES(ctypes.Structure):
    _fields_ = [("nLength", wt.DWORD), ("lpSecurityDescriptor", wt.LPVOID), ("bInheritHandle", wt.BOOL)]


class SID_AND_ATTRIBUTES(ctypes.Structure):
    _fields_ = [("Sid", wt.LPVOID), ("Attributes", wt.DWORD)]


class SECURITY_CAPABILITIES(ctypes.Structure):
    _fields_ = [("AppContainerSid", wt.LPVOID), ("Capabilities", ctypes.POINTER(SID_AND_ATTRIBUTES)),
                ("CapabilityCount", wt.DWORD), ("Reserved", wt.DWORD)]


class STARTUPINFOW(ctypes.Structure):
    _fields_ = [("cb", wt.DWORD), ("lpReserved", wt.LPWSTR), ("lpDesktop", wt.LPWSTR), ("lpTitle", wt.LPWSTR),
                ("dwX", wt.DWORD), ("dwY", wt.DWORD), ("dwXSize", wt.DWORD), ("dwYSize", wt.DWORD),
                ("dwXCountChars", wt.DWORD), ("dwYCountChars", wt.DWORD), ("dwFillAttribute", wt.DWORD),
                ("dwFlags", wt.DWORD), ("wShowWindow", wt.WORD), ("cbReserved2", wt.WORD),
                ("lpReserved2", ctypes.POINTER(ctypes.c_byte)), ("hStdInput", wt.HANDLE),
                ("hStdOutput", wt.HANDLE), ("hStdError", wt.HANDLE)]


class STARTUPINFOEXW(ctypes.Structure):
    _fields_ = [("StartupInfo", STARTUPINFOW), ("lpAttributeList", wt.LPVOID)]


class PROCESS_INFORMATION(ctypes.Structure):
    _fields_ = [("hProcess", wt.HANDLE), ("hThread", wt.HANDLE), ("dwProcessId", wt.DWORD), ("dwThreadId", wt.DWORD)]


class IO_COUNTERS(ctypes.Structure):
    _fields_ = [(n, ctypes.c_ulonglong) for n in ("ReadOperationCount", "WriteOperationCount", "OtherOperationCount",
                                                  "ReadTransferCount", "WriteTransferCount", "OtherTransferCount")]


class JOBOBJECT_BASIC_LIMIT_INFORMATION(ctypes.Structure):
    _fields_ = [("PerProcessUserTimeLimit", ctypes.c_longlong), ("PerJobUserTimeLimit", ctypes.c_longlong),
                ("LimitFlags", wt.DWORD), ("MinimumWorkingSetSize", ctypes.c_size_t),
                ("MaximumWorkingSetSize", ctypes.c_size_t), ("ActiveProcessLimit", wt.DWORD),
                ("Affinity", ctypes.c_size_t), ("PriorityClass", wt.DWORD), ("SchedulingClass", wt.DWORD)]


class JOBOBJECT_EXTENDED_LIMIT_INFORMATION(ctypes.Structure):
    _fields_ = [("BasicLimitInformation", JOBOBJECT_BASIC_LIMIT_INFORMATION), ("IoInfo", IO_COUNTERS),
                ("ProcessMemoryLimit", ctypes.c_size_t), ("JobMemoryLimit", ctypes.c_size_t),
                ("PeakProcessMemoryUsed", ctypes.c_size_t), ("PeakJobMemoryUsed", ctypes.c_size_t)]


k32.CreatePipe.argtypes = [ctypes.POINTER(wt.HANDLE), ctypes.POINTER(wt.HANDLE), ctypes.POINTER(SECURITY_ATTRIBUTES), wt.DWORD]
k32.SetHandleInformation.argtypes = [wt.HANDLE, wt.DWORD, wt.DWORD]
k32.InitializeProcThreadAttributeList.argtypes = [wt.LPVOID, wt.DWORD, wt.DWORD, ctypes.POINTER(ctypes.c_size_t)]
k32.UpdateProcThreadAttribute.argtypes = [wt.LPVOID, wt.DWORD, ctypes.c_size_t, wt.LPVOID, ctypes.c_size_t, wt.LPVOID, wt.LPVOID]
k32.DeleteProcThreadAttributeList.argtypes = [wt.LPVOID]
k32.CreateProcessW.argtypes = [wt.LPCWSTR, wt.LPWSTR, wt.LPVOID, wt.LPVOID, wt.BOOL, wt.DWORD, wt.LPVOID, wt.LPCWSTR,
                               ctypes.POINTER(STARTUPINFOEXW), ctypes.POINTER(PROCESS_INFORMATION)]
k32.WaitForSingleObject.argtypes = [wt.HANDLE, wt.DWORD]
k32.WaitForSingleObject.restype = wt.DWORD
k32.GetExitCodeProcess.argtypes = [wt.HANDLE, ctypes.POINTER(wt.DWORD)]
k32.TerminateProcess.argtypes = [wt.HANDLE, wt.UINT]
k32.CloseHandle.argtypes = [wt.HANDLE]
k32.CreateJobObjectW.argtypes = [wt.LPVOID, wt.LPCWSTR]
k32.CreateJobObjectW.restype = wt.HANDLE
k32.SetInformationJobObject.argtypes = [wt.HANDLE, ctypes.c_int, wt.LPVOID, wt.DWORD]
k32.AssignProcessToJobObject.argtypes = [wt.HANDLE, wt.HANDLE]
k32.ResumeThread.argtypes = [wt.HANDLE]
uenv.CreateAppContainerProfile.argtypes = [wt.LPCWSTR, wt.LPCWSTR, wt.LPCWSTR, wt.LPVOID, wt.DWORD, ctypes.POINTER(wt.LPVOID)]
uenv.CreateAppContainerProfile.restype = ctypes.c_long
uenv.DeriveAppContainerSidFromAppContainerName.argtypes = [wt.LPCWSTR, ctypes.POINTER(wt.LPVOID)]
uenv.DeriveAppContainerSidFromAppContainerName.restype = ctypes.c_long
adv.ConvertSidToStringSidW.argtypes = [wt.LPVOID, ctypes.POINTER(wt.LPWSTR)]
adv.ConvertStringSidToSidW.argtypes = [wt.LPCWSTR, ctypes.POINTER(wt.LPVOID)]


class SandboxError(RuntimeError):
    pass


_sids: dict[str, tuple] = {}
_granted: set[tuple[str, str]] = set()
_lock = threading.Lock()


def available() -> bool:
    return os.name == "nt"


def profile_sid(profile: str = PROFILE_NAME) -> tuple[wt.LPVOID, str]:
    """Each role gets its own AppContainer profile, so grants to one never reach another."""
    with _lock:
        if profile in _sids:
            return _sids[profile]
        sid = wt.LPVOID()
        hr = uenv.CreateAppContainerProfile(profile, f"Attest {profile}", "Attest isolation profile",
                                            None, 0, ctypes.byref(sid))
        if hr != 0:
            sid = wt.LPVOID()
            hr2 = uenv.DeriveAppContainerSidFromAppContainerName(profile, ctypes.byref(sid))
            if hr2 != 0:
                raise SandboxError(f"could not create the AppContainer profile (0x{hr & 0xffffffff:08x})")
        s = wt.LPWSTR()
        if not adv.ConvertSidToStringSidW(sid, ctypes.byref(s)):
            raise SandboxError("could not read the AppContainer SID")
        _sids[profile] = (sid, s.value)
        return _sids[profile]


def grant(path: Path, write: bool = False, profile: str = PROFILE_NAME) -> None:
    """Grant a profile read+execute (or modify) on a directory tree. Idempotent; cached on disk."""
    _, sid = profile_sid(profile)
    path = Path(path).resolve()
    key = (str(path).lower(), ("M" if write else "RX") + "@" + profile)
    if key in _granted:
        return
    marker_dir = Path(os.environ.get("LOCALAPPDATA", Path.home())) / "attest" / "sandbox-grants"
    marker_dir.mkdir(parents=True, exist_ok=True)
    import hashlib
    marker = marker_dir / (hashlib.sha256(("|".join(key) + sid).encode()).hexdigest()[:24])
    if not marker.exists():
        right = "(OI)(CI)(M)" if write else "(OI)(CI)(RX)"
        proc = subprocess.run(["icacls", str(path), "/grant", f"*{sid}:{right}", "/T", "/C", "/Q"],
                              capture_output=True, text=True)
        if proc.returncode != 0:
            raise SandboxError(f"could not grant the sandbox access to {path}: {proc.stdout} {proc.stderr}")
        marker.write_text(str(path), encoding="utf-8")
    _granted.add(key)


def _job() -> wt.HANDLE:
    job = k32.CreateJobObjectW(None, None)
    info = JOBOBJECT_EXTENDED_LIMIT_INFORMATION()
    info.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE | JOB_OBJECT_LIMIT_PROCESS_MEMORY
    info.ProcessMemoryLimit = 6 * 1024 ** 3
    k32.SetInformationJobObject(job, JobObjectExtendedLimitInformation, ctypes.byref(info), ctypes.sizeof(info))
    return job


STANDARD_ENV = ["SystemRoot", "SystemDrive", "windir", "USERPROFILE", "LOCALAPPDATA", "APPDATA", "TEMP", "TMP",
                "PATH", "USERNAME", "HOMEDRIVE", "HOMEPATH", "COMPUTERNAME", "ProgramData", "PUBLIC",
                "ALLUSERSPROFILE", "PATHEXT", "NUMBER_OF_PROCESSORS", "PROCESSOR_ARCHITECTURE"]


def _env_block(env: dict[str, str]) -> ctypes.Array:
    """Windows needs the standard variables to set up an AppContainer process; nothing else is passed."""
    full = {k: os.environ[k] for k in STANDARD_ENV if k in os.environ}
    full.update(env)
    items = "".join(f"{k}={v}\0" for k, v in sorted(full.items(), key=lambda kv: kv[0].upper())) + "\0"
    return ctypes.create_unicode_buffer(items, len(items) + 1)


INTERNET_CLIENT = "S-1-15-3-1"  # well-known capability SID: outbound network access


def run(cmd: list[str], cwd: Path, env: dict[str, str], timeout: float, stdin: str | None,
        profile: str = PROFILE_NAME, network: bool = False) -> tuple[int, str, str, bool, float]:
    """Run a command inside an AppContainer. Returns (exit code, stdout, stderr, timed_out, seconds).
    `network=True` grants only the internetClient capability (used for model CLIs, never for code under test)."""
    sid, _ = profile_sid(profile)
    sa = SECURITY_ATTRIBUTES(ctypes.sizeof(SECURITY_ATTRIBUTES), None, True)
    pipes = {}
    for name in ("in", "out", "err"):
        r, w = wt.HANDLE(), wt.HANDLE()
        if not k32.CreatePipe(ctypes.byref(r), ctypes.byref(w), ctypes.byref(sa), 0):
            raise SandboxError("CreatePipe failed")
        pipes[name] = (r, w)
    # Parent ends must not be inherited.
    k32.SetHandleInformation(pipes["in"][1], HANDLE_FLAG_INHERIT, 0)
    k32.SetHandleInformation(pipes["out"][0], HANDLE_FLAG_INHERIT, 0)
    k32.SetHandleInformation(pipes["err"][0], HANDLE_FLAG_INHERIT, 0)
    child = (wt.HANDLE * 3)(pipes["in"][0], pipes["out"][1], pipes["err"][1])

    size = ctypes.c_size_t()
    k32.InitializeProcThreadAttributeList(None, 2, 0, ctypes.byref(size))
    attr = ctypes.create_string_buffer(size.value)
    if not k32.InitializeProcThreadAttributeList(attr, 2, 0, ctypes.byref(size)):
        raise SandboxError("InitializeProcThreadAttributeList failed")
    cap_arr = None
    if network:
        csid = wt.LPVOID()
        if not adv.ConvertStringSidToSidW(INTERNET_CLIENT, ctypes.byref(csid)):
            raise SandboxError("could not build the network capability SID")
        cap_arr = (SID_AND_ATTRIBUTES * 1)(SID_AND_ATTRIBUTES(csid, 0x00000004))  # SE_GROUP_ENABLED
    caps = SECURITY_CAPABILITIES(sid, ctypes.cast(cap_arr, ctypes.POINTER(SID_AND_ATTRIBUTES)) if cap_arr else None,
                                 1 if cap_arr else 0, 0)
    if not k32.UpdateProcThreadAttribute(attr, 0, PROC_THREAD_ATTRIBUTE_SECURITY_CAPABILITIES, ctypes.byref(caps),
                                         ctypes.sizeof(caps), None, None):
        raise SandboxError("could not attach the AppContainer to the process")
    if not k32.UpdateProcThreadAttribute(attr, 0, PROC_THREAD_ATTRIBUTE_HANDLE_LIST, child, ctypes.sizeof(child),
                                         None, None):
        raise SandboxError("could not restrict inherited handles")
    si = STARTUPINFOEXW()
    si.StartupInfo.cb = ctypes.sizeof(STARTUPINFOEXW)
    si.StartupInfo.dwFlags = STARTF_USESTDHANDLES
    si.StartupInfo.hStdInput, si.StartupInfo.hStdOutput, si.StartupInfo.hStdError = child[0], child[1], child[2]
    si.lpAttributeList = ctypes.cast(attr, wt.LPVOID)
    pi = PROCESS_INFORMATION()
    cmdline = ctypes.create_unicode_buffer(subprocess.list2cmdline(cmd))
    block = _env_block(env)
    ok = k32.CreateProcessW(None, cmdline, None, None, True,
                            EXTENDED_STARTUPINFO_PRESENT | CREATE_UNICODE_ENVIRONMENT | CREATE_NO_WINDOW | CREATE_SUSPENDED,
                            ctypes.cast(block, wt.LPVOID), str(cwd), ctypes.byref(si), ctypes.byref(pi))
    err = ctypes.get_last_error()
    k32.DeleteProcThreadAttributeList(attr)
    for h in child:
        k32.CloseHandle(h)
    if not ok:
        for name in ("in", "out", "err"):
            k32.CloseHandle(pipes[name][0] if name != "in" else pipes[name][1])
        raise SandboxError(f"CreateProcessW failed in the sandbox (error {err}) for {cmd[0]}")
    job = _job()
    k32.AssignProcessToJobObject(job, pi.hProcess)
    k32.ResumeThread(pi.hThread)
    t0 = time.time()
    fin = os.fdopen(msvcrt.open_osfhandle(pipes["in"][1].value, 0), "wb")
    fout = os.fdopen(msvcrt.open_osfhandle(pipes["out"][0].value, 0), "rb")
    ferr = os.fdopen(msvcrt.open_osfhandle(pipes["err"][0].value, 0), "rb")
    buf: dict[str, bytes] = {}

    def reader(name, f):
        buf[name] = f.read()
    ts = [threading.Thread(target=reader, args=("out", fout), daemon=True),
          threading.Thread(target=reader, args=("err", ferr), daemon=True)]
    for t in ts:
        t.start()

    def writer():
        try:
            if stdin:
                fin.write(stdin.encode("utf-8"))
        except OSError:
            pass
        finally:
            try:
                fin.close()
            except OSError:
                pass
    tw = threading.Thread(target=writer, daemon=True)
    tw.start()
    res = k32.WaitForSingleObject(pi.hProcess, int(timeout * 1000) if timeout else INFINITE)
    timed_out = res == WAIT_TIMEOUT
    if timed_out:
        k32.TerminateProcess(pi.hProcess, 1)
        k32.WaitForSingleObject(pi.hProcess, 5000)
    code = wt.DWORD()
    k32.GetExitCodeProcess(pi.hProcess, ctypes.byref(code))
    for t in ts:
        t.join(10)
    k32.CloseHandle(pi.hThread)
    k32.CloseHandle(pi.hProcess)
    k32.CloseHandle(job)
    return (code.value, buf.get("out", b"").decode("utf-8", "replace"), buf.get("err", b"").decode("utf-8", "replace"),
            timed_out, time.time() - t0)
