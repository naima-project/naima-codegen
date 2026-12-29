class $To {
  private b = new Uint8Array(64);
  private n = 0;
  private room(more: number): void {
    if (this.n + more <= this.b.length) return;
    const b = new Uint8Array(Math.max(2 * this.b.length, this.n + more));
    b.set(this.b);
    this.b = b;
  }
  byte(x: number): void {
    this.room(1);
    this.b[this.n++] = x;
  }
  all(v: Uint8Array): void {
    this.room(v.length);
    this.b.set(v, this.n);
    this.n += v.length;
  }
  done(): Uint8Array {
    return this.b.slice(0, this.n);
  }
}
class $From {
  private n = 0;
  constructor(private readonly b: Uint8Array) {}
  byte(): number {
    const x = this.b[this.n++];
    return x === undefined ? $none() : x;
  }
  all(n: number): Uint8Array {
    if (this.n + n > this.b.length) $none();
    this.n += n;
    return this.b.slice(this.n - n, this.n);
  }
  left(): number {
    return this.b.length - this.n;
  }
}
/** The bytes that this writes. */
function $bytes(put: (o: $To) => void): Uint8Array {
  const o = new $To();
  put(o);
  return o.done();
}
function $none(): never {
  throw new RangeError("these bytes are no word of this program");
}
/** A place, a length, or a number of 32 bits or fewer. Seven bits in each byte, the low ones first; the highest bit says that more follow. */
function $put_place(o: $To, n: number): void {
  while (n > 127) {
    o.byte((n % 128) + 128);
    n = Math.floor(n / 128);
  }
  o.byte(n);
}
function $place(b: $From): number {
  let n = 0;
  for (let by = 1; ; by *= 128) {
    const x = b.byte();
    const bits = x % 128;
    n += bits * by;
    if (!Number.isSafeInteger(n)) $none();
    if (x < 128) return by === 1 || bits > 0 ? n : $none();
  }
}
function $put_number(o: $To, n: number, low: number, high: number): void {
  if (!Number.isSafeInteger(n) || n < low || n > high) throw new RangeError(`${n} is not of its sort`);
  $put_place(o, n);
}
function $get_number(b: $From, low: number, high: number): number {
  const n = $place(b);
  return n < low || n > high ? $none() : n;
}
function $put_signed(o: $To, n: number, high: number): void {
  if (!Number.isSafeInteger(n) || n < -high - 1 || n > high) throw new RangeError(`${n} is not of its sort`);
  o.byte(n < 0 ? 1 : 0);
  $put_place(o, Math.abs(n));
}
function $get_signed(b: $From, high: number): number {
  const below = $get_bool(b);
  const n = $place(b);
  if (n > (below ? high + 1 : high) || (below && n === 0)) $none();
  return below ? -n : n;
}
const $most_64 = (1n << 64n) - 1n;
const $most_128 = (1n << 128n) - 1n;
function $put_big(o: $To, n: bigint, low: bigint, high: bigint): void {
  if (n < low || n > high) throw new RangeError(`${n} is not of its sort`);
  while (n > 127n) {
    o.byte(Number(n % 128n) + 128);
    n /= 128n;
  }
  o.byte(Number(n));
}
function $get_big(b: $From, low: bigint, high: bigint): bigint {
  let n = 0n;
  for (let k = 0n; ; k += 7n) {
    const x = b.byte();
    n |= BigInt(x % 128) << k;
    if (n > high) $none();
    if (x < 128) return (k === 0n || x > 0) && n >= low ? n : $none();
  }
}
function $put_big_signed(o: $To, n: bigint): void {
  if (BigInt.asIntN(64, n) !== n) throw new RangeError(`${n} is not of its sort`);
  $put_int(o, n);
}
function $get_big_signed(b: $From): bigint {
  const n = $get_int(b);
  return BigInt.asIntN(64, n) === n ? n : $none();
}
function $put_int(o: $To, n: bigint): void {
  o.byte(n < 0n ? 1 : 0);
  $put_big(o, n < 0n ? -n : n, 0n, $most_128);
}
function $get_int(b: $From): bigint {
  const below = $get_bool(b);
  const n = $get_big(b, below ? 1n : 0n, $most_128);
  return below ? -n : n;
}
function $put_bool(o: $To, x: boolean): void {
  o.byte(x ? 1 : 0);
}
function $get_bool(b: $From): boolean {
  const x = b.byte();
  return x > 1 ? $none() : x === 1;
}
const $utf8 = new TextEncoder();
const $text = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });
function $put_text(o: $To, x: string): void {
  $put_bytes(o, $utf8.encode(x));
}
function $get_text(b: $From): string {
  return $text.decode($get_bytes(b));
}
function $put_bytes(o: $To, x: Uint8Array): void {
  $put_place(o, x.length);
  o.all(x);
}
function $get_bytes(b: $From): Uint8Array {
  return b.all($place(b));
}
function $put_so_many(o: $To, x: Uint8Array, n: number): void {
  if (x.length !== n) throw new RangeError(`${x.length} bytes, and not ${n}`);
  o.all(x);
}
function $put_row<T>(o: $To, x: readonly T[], n: number, put: (o: $To, x: T) => void): void {
  if (x.length !== n) throw new RangeError(`${x.length} values, and not ${n}`);
  for (const one of x) put(o, one);
}
function $get_row<T>(b: $From, n: number, get: (b: $From) => T): T[] {
  return Array.from({ length: n }, () => get(b));
}
function $put_list<T>(o: $To, x: readonly T[], put: (o: $To, x: T) => void): void {
  $put_place(o, x.length);
  for (const one of x) put(o, one);
}
/** Each element has one byte or more. */
function $get_list<T>(b: $From, get: (b: $From) => T): T[] {
  const n = $place(b);
  return n > b.left() ? $none() : $get_row(b, n, get);
}
/** Its elements in the order of their own bytes, and none twice. */
function $put_set<T>(o: $To, x: readonly T[], put: (o: $To, x: T) => void): void {
  const all = x.map((one) => $bytes((o) => put(o, one))).sort($order_bytes);
  const once = all.filter((one, k) => k === 0 || $order_bytes(all[k - 1] as Uint8Array, one) !== 0);
  $put_list(o, once, (o, one) => o.all(one));
}
function $order_bytes(a: Uint8Array, b: Uint8Array): number {
  for (let k = 0; k < a.length && k < b.length; k++) {
    const by = (a[k] as number) - (b[k] as number);
    if (by !== 0) return by;
  }
  return a.length - b.length;
}
/** The same bytes, given back by the program as the same object, are the same value: nothing is drawn again for it. */
function $once<T>(get: (b: $From) => T): (bytes: Uint8Array) => T {
  const met = new WeakMap<Uint8Array, { is: T }>();
  return (bytes) => {
    let known = met.get(bytes);
    if (known === undefined) met.set(bytes, (known = { is: $whole(bytes, get) }));
    return known.is;
  };
}
function $whole<T>(bytes: Uint8Array, get: (b: $From) => T): T {
  const b = new $From(bytes);
  const x = get(b);
  return b.left() === 0 ? x : $none();
}
