import IoUring

open IoUring

def main : IO Unit := do
  IO.println s!"liburing {majorVersion ()}.{minorVersion ()}"
  let ring ← Ring.init 8
  for i in [0:4] do
    unless ← ring.prepNop (i.toUInt64 + 100) do
      throw <| IO.userError "submission queue full"
  let n ← ring.submitAndWait 4
  IO.println s!"submitted {n}"
  for _ in [0:4] do
    let cqe ← ring.waitCqe
    IO.println s!"cqe: userData={cqe.userData} res={cqe.res} flags={cqe.flags}"
  IO.println s!"peek on empty CQ: {repr (← ring.peekCqe)}"
