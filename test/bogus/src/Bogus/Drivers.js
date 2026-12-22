export const newStore = () => ({ value: 0 });
export const load = (store) => () => store.value;
export const save = (store) => (value) => () => {
  store.value = value;
};
