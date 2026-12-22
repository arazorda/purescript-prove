export const message = (error) => (error instanceof Error ? error.message : String(error));
