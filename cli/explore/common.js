export const message = (error) => (error instanceof Error ? error.message : String(error));

export const count = (n, what) => `${n} ${what}${n === 1 ? "" : "s"}`;

// Lines are { step } or { text }, and only steps get a number.
export const numbered = (lines) => {
  let n = 0;
  return lines.map(({ step, text }) => (step === undefined ? `     ${text}` : `  ${++n}. ${step}`)).join("\n");
};

// Numbers that are the same each time for a seed. Returns one below `n`.
export const generator = (seed) => {
  let state = 1 + ((seed % 2147483646 + 2147483646) % 2147483646);
  const next = () => (state = (state * 48271) % 2147483647);
  // The first ones are small if the seed is.
  for (let i = 0; i < 5; i++) next();
  return (n) => next() % n;
};

// Leaves out what it can from the `list` of what was found. `attempt` gets a shorter one,
// and returns what it finds then, or nothing if that won't do.
export const shorten = (found, attempt) => {
  for (let i = 0; i < found.list.length; ) {
    const again = attempt(found.list.toSpliced(i, 1));
    if (again?.list.length < found.list.length) found = again;
    else i++;
  }
  return found;
};
