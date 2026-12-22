// Which timer can fire next.
//
// Times aren't fixed. A timer never fires early, but it can fire late, and what it
// starts is then late too. So the time of every step is only known through
// inequalities, and an order is possible when all of them hold together. The code
// between two steps is taken to need no time.

// Node and browsers disagree about durations below this, and about ties.
const TOLERANCE = 1;

export class Clock {
  // The earliest possible time of each step. Step 0 is the start.
  times = [0];
  // [from, to, gap] means that `to` comes at least `gap` ms after `from`.
  gaps = [];

  get now() {
    return this.times.length - 1;
  }

  // The inequalities that say `next` fires before the other pending timers, or null
  // if they can't hold. `last` is what fired before it.
  attempt(next, pending, last) {
    const step = this.times.length;
    const added = [[step - 1, step, 0]];
    if (next.after !== undefined) {
      added.push([next.start, step, next.after]);
      // Timers that are due fire in the order they were due, except that Node goes
      // through all of the same duration at once, and that `setImmediate` comes before
      // any timers that become due meanwhile.
      const jumps = next.kind === "immediate" || (last?.kind === next.kind && last.after === next.after && next.start < step - 1);
      for (const other of pending) {
        if (other === next || other.after === undefined) continue;
        if (other.kind === next.kind && other.after === next.after) {
          // The same duration again: first come, first served.
          if (other.seq < next.seq) return null;
          continue;
        }
        if (jumps) continue;
        const gap = next.after - other.after - TOLERANCE;
        if (other.start === next.start && gap > 0) return null;
        if (other.start < next.start || gap > 0) added.push([next.start, other.start, gap]);
      }
    }
    const times = this.solve(added);
    return times && { times, added };
  }

  accept({ times, added }) {
    this.times = times;
    this.gaps.push(...added);
  }

  // What a program sees when it looks at the clock. That settles the time of this step.
  read() {
    const time = this.times[this.now];
    this.gaps.push([0, this.now, time], [this.now, 0, -time]);
    return time;
  }

  solve(added) {
    const times = [...this.times, 0];
    // Usually only the new step has to move.
    const last = times.length - 1;
    for (const [from, to, gap] of added) if (to === last) times[to] = Math.max(times[to], times[from] + gap);
    if (added.every(([from, to, gap]) => times[to] >= times[from] + gap)) return times;
    const gaps = [...this.gaps, ...added];
    for (let round = 0; round <= times.length; round++) {
      let changed = false;
      for (const [from, to, gap] of gaps) {
        if (times[to] < times[from] + gap) {
          times[to] = times[from] + gap;
          changed = true;
        }
      }
      if (!changed) return times;
    }
    // Something would have to come later than itself.
    return null;
  }
}
