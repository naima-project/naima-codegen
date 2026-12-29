// flags: --input born --input hit
// The cost of a word for one member must not grow with how many others there are.
let mut cost = [0.0f64; 2];
for (i, n) in [500u64, 8000].into_iter().enumerate() {
    let mut s = State::initial()?; for k in 0..n { assert!(hears(&mut s, Action::born(k))?); }
    let from = std::time::Instant::now();
    for j in 0..2000u64 { assert!(hears(&mut s, Action::hit(j * 7919 % n))?); }
    cost[i] = from.elapsed().as_secs_f64();
}
assert!(cost[1] < cost[0] * 4.0, "2000 words: {:.4}s with 500 members, {:.4}s with 8000", cost[0], cost[1]);
