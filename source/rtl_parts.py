from typeguard import typechecked

from observations import Observation, ObservationAtom


class RTLVariable:
    @typechecked
    def __init__(self, id: str, width: int):
        self.id = id
        self.width = width


    @typechecked
    def to_invariant(self) -> Observation:
        new_name = self.id
        attrs = [ObservationAtom(new_name, self.width)]
        return Observation(new_name, "1", attrs)


class RTLMemory:
    @typechecked
    def __init__(self, id: str, width: int, size: int, filename: str):
        self.id = id
        self.width = width
        self.size = size
        self.filename = filename

    def to_to_expand(self) -> dict:
        return {"filename": self.filename, "array": self.id.split(".")[-1], "width": self.width, "size": self.size, "mult": "true"}
        
    @typechecked
    def to_invariant(self, i: int) -> Observation:
        new_name = "{}[{}]".format(self.id, i)   # element select, so no expanded per-word wire is needed
        attrs = [ObservationAtom(new_name, self.width)]
        return Observation(new_name, "1", attrs)