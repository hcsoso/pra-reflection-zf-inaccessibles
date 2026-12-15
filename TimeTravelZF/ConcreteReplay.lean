import TimeTravelZF.DrawProgram
import TimeTravelZF.TripProgram
import TimeTravelZF.Targets

/-! Both termination principles now refer to the same concrete program.
Their quantifiers remain different. -/

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic
open Coding Game Stopping

def boardMoves : MovePrograms where
  d := Program.Draw.program
  t := Program.Trip.program
  draws := Program.Draw.correct
  trips := Program.Trip.correct

theorem legal_correct : CodesLegal boardMoves.legal := boardMoves.correct

theorem stop_correct (f : Program 3) :
    (stop (onHistories boardMoves.legal) f).Holds Fin.elim0 ↔
      ∀ a b, ∃ i, ¬ legalCode (b + 1)
        ((history .nodeCode f).eval (three i (b+1) a)) = true :=
  boardMoves.stopping f

theorem stream_correct (f : Program 3) (stream : Nat → Nat → Nat → Move)
    (moves : ∀ N a i, f.eval (three N a i) = (stream N a i).code) :
    (stop (onHistories boardMoves.legal) f).Holds Fin.elim0 ↔
      ∀ N a, 0 < N → Prefixes.StopAt (Legal N) (stream N a) :=
  stop_stream_iff legal_correct f stream moves

theorem maximality_correct {m : Nat} (F : HistoryInduction.Family m) (ρ : Fin m → Nat) :
    (HistoryInduction.instanceFor boardMoves.theory F).Holds ρ ↔
      MaximalityAt (Legal (HistoryInduction.budget F ρ)) (HistoryInduction.propertyAt F ρ) :=
  boardMoves.maximality F ρ

end TimeTravelZF.Arithmetic
