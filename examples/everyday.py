"""Ordinary functions, written with no thought of proofs."""

MOD_ADLER = 65521


def clamp(x: int, low: int, high: int) -> int:
    if x < low:
        return low
    if x > high:
        return high
    return x


def is_leap(year: int) -> bool:
    return year % 4 == 0 and (year % 100 != 0 or year % 400 == 0)


def days_in_month(year: int, month: int) -> int:
    if month == 2:
        return 29 if year % 4 == 0 and (year % 100 != 0 or year % 400 == 0) else 28
    if month == 4 or month == 6 or month == 9 or month == 11:
        return 30
    return 31


def distance(a: "u8", b: "u8") -> int:
    return max(a, b) - min(a, b)


def div(x: "u8", y: "u8") -> int:
    return x // y


def fnv1a(data: bytes) -> int:
    h = 0x811C9DC5
    for byte in data:
        h ^= byte
        h = (h * 0x01000193) & 0xFFFFFFFF
    return h


def adler32(data: bytes) -> int:
    a = 1
    b = 0
    for byte in data:
        a = (a + byte) % MOD_ADLER
        b = (b + a) % MOD_ADLER
    return (b << 16) | a


def bsd_checksum(data: bytes) -> int:
    total = 0
    for byte in data:
        total = (total >> 1) | ((total & 1) << 15)
        total = (total + byte) & 0xFFFF
    return total


def luhn_valid(digits: bytes) -> bool:
    odd = len(digits) % 2 == 1
    total = 0
    for d in digits:
        if odd:
            total += d
        else:
            total += d * 2 - 9 if d * 2 > 9 else d * 2
        odd = not odd
    return total % 10 == 0


def count_above(readings: list[int], limit: int) -> int:
    count = 0
    for r in readings:
        if r > limit:
            count += 1
    return count


def average(values: list[int]) -> int:
    if len(values) == 0:
        return 0
    total = 0
    for v in values:
        total += v
    return total // len(values)


def gcd(a: int, b: int) -> int:
    while b:
        a, b = b, a % b
    return a


def greet(name: str) -> str:
    return "hello " + name


def change(price: int, paid: int) -> int:
    return paid - price
