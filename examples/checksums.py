"""More ordinary functions. `everyday.py` stays as it is, since the evidence in this repository has its hash."""


def bsd_checksum(data: bytes) -> int:
    """What `sum -r` prints."""
    total = 0
    for byte in data:
        total = (total >> 1) | ((total & 1) << 15)
        total = (total + byte) & 0xFFFF
    return total
