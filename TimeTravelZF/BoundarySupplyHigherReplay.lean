import TimeTravelZF.BoundarySupplyHigherPrepare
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

def resumeSaved {Ξ : Aux.Ctx} (rest : Program 3) (L f : Term n)
    (old : Proof Δ (Inputs.passes (checkCode k (compile k (runCode init step rest)))
      (clockAt i) (SourceBudget.input k p)))
    (e : Proof Δ (.eq (event init step (SourceBudget.input k p) (clockAt i))
      (scanning w (.numeral υ) cs a)))
    (rows : Proof Δ (leafRows k α υ (runCode init step rest) Γ (SourceBudget.input k p)
      (clockAt i) q log w xs cs))
    (fuel : Proof Δ (nonzeroTerm (Frame.fuel
      (here k (runCode init step rest) (SourceBudget.input k p) (clockAt i)).board)))
    (phys : Proof Δ (physicalRows k α υ (runCode init step rest) Γ (SourceBudget.input k p)
      (clockAt i) xs cs))
    (slot : Proof Δ (slotBound k (pt w (.numeral υ))))
    (all : Proof Δ (Mobile.live k (runCode init step rest) (SourceBudget.input k p) (clockAt i)
      table log bound pool))
    (hit : Proof Δ (Travel.slot pool h (datum j (formulaAt α₀ υ₀) x t r W m u l A B c C D)))
    (eq : Proof Δ (.eq (recordAt cs) (packet t r m)))
    (room : Proof Δ (Internal.lower
      (here k (runCode init step rest) (SourceBudget.input k p) (clockAt i)).grade bound))
    (small : Proof Δ (Mobile.live k (runCode init step rest) (SourceBudget.input k p) (clockAt i)
      table log d b))
    (le : Proof Δ (Internal.lower (Denials.rank (formulaAt α₀ υ₀)) d))
    (tail : Proof Δ (beforeFork k α₀ υ₀ Ξ (runCode init step rest) (SourceBudget.input k p)
      (clockAt i) q log L (caller cs) u X Y)) :
    Proof Δ (continued k α υ α₀ υ₀ Ξ init step rest p i q log (savedPage L f) w xs cs u l A B c C D a table W b d X Y) := by
  have call := fromPool all hit eq room
  have link := registeredAt call
  have before := recover old
  have now := Proof.conjLeft before
  have reached := Region.Archive.reached old
  have ordered := Proof.conjLeft (Proof.conjLeft (Proof.conjRight reached))
  have edge := unpackEdge (inputAtHead (Γ := Γ) rows phys)
  have inside := Region.regionOfEdge ordered (.conjRight (.conjRight edge)) slot
  have end₀ := execute (Γ := Γ) rest (savedPage L f) old e rows link fuel inside (affordable call) (shape call)
  have result := Proof.conjRight (.conjRight (.conjRight (.conjRight (.conjRight end₀))))
  have out := provide now (first k rest e) fuel inside
  have restored := receiveFork Ξ f out link (.conjRight before) result tail
  have growth := fromFork α₀ υ₀ Ξ restored
  have children := enterChild (Ξ := Ξ) out link (shape call) result growth
  have entry := Proof.conjIntro end₀ (Proof.conjIntro (witnessEq out link) children)
  have done := deliver rest call e old now fuel slot
  exact .conjIntro entry (.conjIntro done (preserveSmaller rest small e now fuel slot done le))

def replayLaw (k α υ α₀ υ₀ : Nat) (Γ Ξ : Aux.Ctx) (init : Program 1) (step rest : Program 3)
    (p i q log L w xs cs u l A B c C D a table W b d pool bound h j x t r m X Y f : Term n) :=
  let driver := runCode init step rest
  let g := SourceBudget.input k p
  let tick := clockAt i
  let row := here k driver g tick
  let F := formulaAt α₀ υ₀
  Formula.imp (Inputs.passes (checkCode k (compile k driver)) tick g)
    (.imp (.eq (event init step g tick) (scanning w (.numeral υ) cs a))
    (.imp (leafRows k α υ driver Γ g tick q log w xs cs)
    (.imp (nonzeroTerm (Frame.fuel row.board))
    (.imp (physicalRows k α υ driver Γ g tick xs cs)
    (.imp (slotBound k (pt w (.numeral υ)))
    (.imp (Mobile.live k driver g tick table log bound pool)
    (.imp (Travel.slot pool h (datum j F x t r W m u l A B c C D))
    (.imp (.eq (recordAt cs) (packet t r m))
    (.imp (Internal.lower row.grade bound)
    (.imp (Mobile.live k driver g tick table log d b)
    (.imp (Internal.lower (Denials.rank F) d)
    (.imp (beforeFork k α₀ υ₀ Ξ driver g tick q log L (caller cs) u X Y)
      (continued k α υ α₀ υ₀ Ξ init step rest p i q log (savedPage L f) w xs cs u l A B c C D a table W b d X Y)))))))))))))

def replayLawProof (k α υ α₀ υ₀ : Nat) (Γ Ξ : Aux.Ctx) (init : Program 1) (step rest : Program 3)
    (p i q log L w xs cs u l A B c C D a table W b d pool bound h j x t r m X Y f : Term n) :
    Proof Δ (replayLaw k α υ α₀ υ₀ Γ Ξ init step rest p i q log L w xs cs u l A B c C D a table W b d pool bound h j x t r m X Y f) := by
  unfold replayLaw
  dsimp only
  repeat apply Proof.impIntro
  exact resumeSaved (Γ := Γ) (Ξ := Ξ) rest L f (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))

def replayInPRA (k α υ α₀ υ₀ : Nat) (Γ Ξ : Aux.Ctx) (init : Program 1) (step rest : Program 3) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (replayLaw k α υ α₀ υ₀ Γ Ξ init step rest
      (.var 30) (.var 29) (.var 28) (.var 27) (.var 26) (.var 25) (.var 24) (.var 23) (.var 22) (.var 21) (.var 20) (.var 19) (.var 18) (.var 17) (.var 16) (.var 15)
      (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact replayLawProof k α υ α₀ υ₀ Γ Ξ init step rest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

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
