fn next_order(edges: &mut [(usize, usize)]) -> bool {
    let Some(pivot) = (0..edges.len().saturating_sub(1))
        .rev()
        .find(|&i| edges[i] < edges[i + 1])
    else {
        return false;
    };
    let successor = (pivot + 1..edges.len())
        .rev()
        .find(|&i| edges[i] > edges[pivot])
        .unwrap();
    edges.swap(pivot, successor);
    edges[pivot + 1..].reverse();
    true
}

fn check(n: usize, expected_numerator: u64, expected_denominator: u64) {
    let mut edges: Vec<_> = (0..n)
        .flat_map(|x| (x + 1..n).map(move |y| (x, y)))
        .collect();
    let m = edges.len();
    let scale = (1..=m as u64).product::<u64>();
    let mut weights = 0u64;
    let mut scores = 0u64;
    let mut orders = 0u64;
    loop {
        let mut parts: [usize; 5] = [0, 1, 2, 3, 4];
        let mut degrees = [0u64; 5];
        let mut blocks = n;
        for (i, &(x, y)) in edges.iter().enumerate() {
            weights += (blocks - 1) as u64 * (scale / (m - i) as u64);
            let mut deficit = 0i64;
            for &(a, b) in &edges[i..] {
                if parts[a] != parts[b] {
                    deficit += 8 - 2 * ((degrees[a] + degrees[b]) as i64);
                }
            }
            assert_eq!(deficit, (4 * n * (blocks - 1)) as i64);
            if parts[x] != parts[y] {
                let from = parts[y];
                let to = parts[x];
                for entry in parts.iter_mut().take(n) {
                    if *entry == from {
                        *entry = to;
                    }
                }
                degrees[x] += 1;
                degrees[y] += 1;
                blocks -= 1;
            }
        }
        assert_eq!(blocks, 1);
        scores += degrees.iter().map(|d| d * d.saturating_sub(1)).sum::<u64>();
        orders += 1;
        if !next_order(&mut edges) {
            break;
        }
    }
    assert_eq!(orders, scale);
    assert_eq!(scores * expected_denominator, orders * expected_numerator);
    assert_eq!(scores * scale + 4 * n as u64 * weights, 8 * (n as u64 - 1) * orders * scale);
    println!("K{n}: {orders} ranks, exact mean degree score {expected_numerator}/{expected_denominator}");
}

fn main() {
    check(2, 0, 1);
    check(3, 2, 1);
    check(4, 68, 15);
    check(5, 919, 126);
}
