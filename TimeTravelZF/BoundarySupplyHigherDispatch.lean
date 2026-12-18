import TimeTravelZF.BoundarySupplyHigherTransport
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

def dispatchLaw (k α υ α₀ υ₀ : Nat) (Γ Ξ : Aux.Ctx) (init : Program 1) (step rest : Program 3)
    (p i q log L w xs cs a table b d pool bound h X Y f z pc o past V ann kids U I J suffix idx origin inner code : Term n) :=
  let driver := runCode init step rest
  let g := SourceBudget.input k p
  let tick := clockAt i
  let row := here k driver g tick
  let F := formulaAt α₀ υ₀
  let ctx : Term n := val (Source.Quote.contextP (forkContext α₀ υ₀ Ξ))
  let next := extendedLog k driver g z pc F o past V X ctx ann kids
  let labels := Waiting.pad (saveLabels L U I J) row.log
  let item := Env.get pool h
  let u := fst (fst (snd item))
  let l := fst (snd (fst (snd item)))
  let A := snd (snd (fst (snd item)))
  let B := fst (fst (snd (snd item)))
  let c := snd (fst (snd (snd item)))
  let C := fst (snd (snd (snd item)))
  let D := snd (snd (snd (snd item)))
  let W := fst (snd (snd (fst item)))
  Formula.imp (Inputs.passes (checkCode k (compile k driver)) tick g)
    (.imp (.eq (event init step g tick) (scanning w (.numeral υ) cs a))
    (.imp (leafRows k α υ driver Γ g tick q log w xs cs)
    (.imp (nonzeroTerm (Frame.fuel row.board))
    (.imp (physicalRows k α υ driver Γ g tick xs cs)
    (.imp (slotBound k (pt w (.numeral υ)))
    (.imp (Mobile.live k driver g tick table log bound pool)
    (.imp (Waiting.selected pool h (size past) F (recordAt cs))
    (.imp (Internal.lower row.grade bound)
    (.imp (Mobile.live k driver g tick table log d b)
    (.imp (Internal.lower (Denials.rank F) d)
    (.imp (Internal.lower tick (two z))
    (.imp (launched k driver g z table pc F o q past L V X ctx ann kids Y U I J)
    (.imp (.eq log (Travel.cat next suffix))
    (.conj (continued k α υ α₀ υ₀ Ξ init step rest p i q log (savedPage labels f)
        w xs cs u l A B c C D a table W b d X Y)
      (Waiting.follow k g b cs u l A B c C D idx origin inner code)))))))))))))))

def dispatchLawProof (k α υ α₀ υ₀ : Nat) (Γ Ξ : Aux.Ctx) (init : Program 1) (step rest : Program 3)
    (p i q log L w xs cs a table b d pool bound h X Y f z pc o past V ann kids U I J suffix idx origin inner code : Term n) :
    Proof Δ (dispatchLaw k α υ α₀ υ₀ Γ Ξ init step rest p i q log L w xs cs a table b d pool bound h X Y f z pc o past V ann kids U I J suffix idx origin inner code) := by
  unfold dispatchLaw
  dsimp only
  repeat apply Proof.impIntro
  refine .conjIntro ?_ ?_
  · exact recallAt (Γ := Γ) (Ξ := Ξ) (z := z) (pc := pc) (o := o) (past := past)
      (V := V) (ann := ann) (kids := kids) (U := U) (I := I) (J := J) (S := suffix)
      (pool := pool) (h := h) (j := fst (fst (fst (Env.get pool h))))
      (t := Waiting.noteOf (Env.get pool h)) (r := Waiting.refOf (Env.get pool h))
      (m := Waiting.imagesOf (Env.get pool h)) (x := snd (snd (fst (fst (Env.get pool h)))))
      rest L f (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))
      (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))
      (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
      (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
      (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
      (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
      (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
      (Waiting.selectedHit (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
      (.conjRight (.conjRight (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
      (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
      (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
      (.logical (.premise (.succ (.succ (.succ .zero)))))
      (.logical (.premise (.succ (.succ .zero))))
      (.logical (.premise (.succ .zero)))
      (.logical (.premise .zero))
      (.conjRight (.conjLeft (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
  · exact Waiting.followProof idx origin inner code
      (Waiting.activeSelection (pool := pool) (h := h) (j := size past)
        (f := formulaAt α₀ υ₀) (bound := bound) (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero))))))))
      (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))

def dispatchInPRA (k α υ α₀ υ₀ : Nat) (Γ Ξ : Aux.Ctx) (init : Program 1) (step rest : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (dispatchLaw k α υ α₀ υ₀ Γ Ξ init step rest
      (.var 32) (.var 31) (.var 30) (.var 29) (.var 28) (.var 27) (.var 26) (.var 25) (.var 24) (.var 23) (.var 22) (.var 21) (.var 20) (.var 19) (.var 18) (.var 17) (.var 16)
      (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact dispatchLawProof k α υ α₀ υ₀ Γ Ξ init step rest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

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
