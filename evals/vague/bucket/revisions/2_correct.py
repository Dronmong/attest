def bucket(x: int, width: int) -> int:
    """Bucket index of x: buckets are [k*width, (k+1)*width), so negatives go to negative buckets."""
    return x // width
