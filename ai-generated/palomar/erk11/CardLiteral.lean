module

public import CardCode

@[expose] public section
namespace ERKPhysical
namespace Cards
def nodeIds : List Nat := [1304, 8, 0, 1, 2, 9, 5, 3, 125, 7]
def wIds : List Nat := [4783, 4800, 4817, 4834, 4851, 4868, 4885, 4902, 4919, 4936]
def nodeRef := nodeIds.map some
end Cards
end ERKPhysical
