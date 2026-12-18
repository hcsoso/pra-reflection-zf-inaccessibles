import TimeTravelZF.BoundarySupplyHigherSuffix
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

namespace Physical
open ChoiceBatch (Link linked)
variable {log ctx cs key mark pivot tick₁ tick₂ credit hist₁ hist₂ : Term n}

open Travel.Agreement.ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
variable {receiver : Term n}


namespace Opening
namespace Birth
open Cert.Vault.Special
open Prefix.Check (entries)
variable {ar past : Term n}

namespace OrdinaryCall
variable {table frame deps ann kids : Term n}

open Annotation (keyDot markDot keyData markData counter)
open Travel.Funding (required depth demand)

namespace Saved
open Track.Batch (Directed)
open Prefix.Check (project)
variable {Y Z : Term n}

namespace Dependencies
variable {book row : Term n}
open Travel (size)

variable {T : Term n}
open Track.Batch (packet)

namespace Scope
variable {ledger : Term n}
open Exit (neg)

namespace Coverage
variable {slots : Term n}
open Annotation (consEq)

namespace Directory
variable {dir orig ident : Term n}
open Links.History (item)

namespace Stage

namespace Mobile
variable {pool bound : Term n}

namespace RoofStep

variable {α υ : Nat} {child : Aux.Tree} {bs : List Bool} {env : Term n}
open Command (witnessSite higherBody)

open Positive.FirstCut (continueAt)
variable {cursorCode objectsCode : Program 3}

open Prefix.Check (paged)
open Ledger.Seal

open Regularity
open Ledger.Facts (pt)
variable {α₀ υ₀ : Nat}

open Paste.Route
open ObjectWalk (pairElim)

namespace Higher
open Aux.Boundary (higher localRoofs withHigher)

namespace Control
variable {init : Program 1} {step rest : Program 3}

open Travel.Birth (boundedEdge)

/-- Replay from the actual issuing cut when its caller is still present in
    the current pool and the logical log has an arbitrary appended suffix. -/
def deferredLaw (k α υ α₀ υ₀ : Nat) (Γ Ξ : Aux.Ctx) (init : Program 1) (step rest : Program 3)
    (p i q log L w xs cs a table W b d pool bound h X Y f start pc l past ann kids j r z suffix : Term n) :=
  let driver := runCode init step rest
  let g := SourceBudget.input k p
  let tick := clockAt i
  let row := here k driver g tick
  let F := formulaAt (n := n) α₀ υ₀
  let ctx : Term n := val (Source.Quote.contextP (forkContext α₀ υ₀ Ξ))
  let N := (header g).budget
  let mid := here k driver g (.unary .succ start)
  let body := debit mid.board
  let key := Series.handle k N mid.log body .zero 0
  let mark := Series.handle k N mid.log body .zero 1
  let A := time k N mid.log body .zero 0
  let B := time k N mid.log body .zero 1
  let u := ChoiceBatch.savedAt k driver g (.unary .succ start) .zero
  let labels := Waiting.pad (saveLabels L j r z) row.log
  let next := extendedLog k driver g start pc F l past W X ctx ann kids
  Formula.imp (Inputs.passes (checkCode k (compile k driver)) tick g)
    (.imp (.eq (event init step g tick) (scanning w (.numeral υ) cs a))
    (.imp (leafRows k α υ driver Γ g tick q log w xs cs)
    (.imp (nonzeroTerm (Frame.fuel row.board))
    (.imp (physicalRows k α υ driver Γ g tick xs cs)
    (.imp (slotBound k (pt w (.numeral υ)))
    (.imp (Mobile.live k driver g tick table log bound pool)
    (.imp (Travel.slot pool h (freshItem k driver g start pc F l past W X ctx ann kids))
    (.imp (.eq (recordAt cs) (cutPacket k driver g start pc F l past W X ctx ann kids))
    (.imp (Internal.lower row.grade bound)
    (.imp (Mobile.live k driver g tick table log d b)
    (.imp (Internal.lower (Denials.rank F) d)
    (.imp (Internal.lower tick (two start))
    (.imp (launched k driver g start table pc F l q past L W X ctx ann kids Y j r z)
    (.imp (.eq log (Travel.cat next suffix))
      (continued k α υ α₀ υ₀ Ξ init step rest p i q log (savedPage labels f) w xs cs u .zero
        A B N (indices key) (indices mark) a table W b d X Y)))))))))))))))

def deferredLawProof (k α υ α₀ υ₀ : Nat) (Γ Ξ : Aux.Ctx) (init : Program 1) (step rest : Program 3)
    (p i q log L w xs cs a table W b d pool bound h X Y f start pc l past ann kids j r z suffix : Term n) :
    Proof Δ (deferredLaw k α υ α₀ υ₀ Γ Ξ init step rest p i q log L w xs cs a table W b d pool bound h X Y f start pc l past ann kids j r z suffix) := by
  let driver := runCode init step rest
  let g := SourceBudget.input k p
  let tick := clockAt i
  let row := here k driver g tick
  let F := formulaAt (n := n) α₀ υ₀
  let ctx : Term n := val (Source.Quote.contextP (forkContext α₀ υ₀ Ξ))
  let N := (header g).budget
  let mid := here k driver g (.unary .succ start)
  let body := debit mid.board
  let key := Series.handle k N mid.log body .zero 0
  let mark := Series.handle k N mid.log body .zero 1
  let A := time k N mid.log body .zero 0
  let B := time k N mid.log body .zero 1
  let u := ChoiceBatch.savedAt k driver g (.unary .succ start) .zero
  let labels := Waiting.pad (saveLabels L j r z) row.log
  unfold deferredLaw
  dsimp only
  repeat apply Proof.impIntro
  refine Proof.impElim (Proof.impElim (Proof.impElim (Proof.impElim (Proof.impElim (Proof.impElim (Proof.impElim (Proof.impElim (Proof.impElim (Proof.impElim (Proof.impElim (Proof.impElim (Proof.impElim (replayLawProof k α υ α₀ υ₀ Γ Ξ init step rest
    p i q log labels w xs cs u .zero A B N (indices key) (indices mark) a table W b d pool bound h
    (size past) (Travel.denial key mark (dest l pc W) X) (newNote k driver g start pc l W X)
    (reference past F ctx ann kids) (Env.obj W) X Y f)
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))) ?_
  exact Waiting.laterFork (Ξ := Ξ) (a := suffix) assumeEq
    (delayFork α₀ υ₀ Ξ (i := start) (table := table) (pc := pc) (l := l)
      (log := past) (L := L) (w := W) (xs := X) (ann := ann) (kids := kids)
      (cs := Y) (h := j) (j := r) (r := z)
      (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))) (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero))) (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))

def deferredInPRA (k α υ α₀ υ₀ : Nat) (Γ Ξ : Aux.Ctx) (init : Program 1) (step rest : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (deferredLaw k α υ α₀ υ₀ Γ Ξ init step rest
      (.var 28) (.var 27) (.var 26) (.var 25) (.var 24) (.var 23) (.var 22) (.var 21) (.var 20) (.var 19) (.var 18) (.var 17) (.var 16) (.var 15) (.var 14)
      (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact deferredLawProof k α υ α₀ υ₀ Γ Ξ init step rest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Control
end Higher
end RoofStep
end Mobile
end Stage
end Directory
end Coverage
end Scope
end Dependencies
end Saved
end OrdinaryCall
end Birth
end Opening
end Physical
end Supply
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
