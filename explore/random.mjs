// Numbers that are the same each time for a seed. Returns one below `n`.
export const generator = (seed) => {
  let state = 1 + (seed % 2147483646);
  const next = () => (state = (state * 48271) % 2147483647);
  // The first ones are small if the seed is.
  for (let i = 0; i < 5; i++) next();
  return (n) => next() % n;
};

// The explorer replaces the clock of the programs it runs.
const clock = performance.now.bind(performance);

// Leaves out as much of a list as it can. `attempt` gets a shorter one, and returns
// what came of it if that will do, as { list, ... }, whose list may be shorter still.
export const shorten = async (first, attempt, patience = 5000) => {
  const started = clock();
  let best = first;
  for (let size = best.list.length; size >= 1; ) {
    let better = false;
    for (let i = 0; i < best.list.length; ) {
      if (clock() - started > patience) return best;
      const found = await attempt([...best.list.slice(0, i), ...best.list.slice(i + size)]);
      if (found && found.list.length < best.list.length) {
        best = found;
        better = true;
      } else i += size;
    }
    if (size > 1) size = Math.floor(size / 2);
    else if (!better) return best;
  }
  return best;
};
