import TimeTravelZF.BoundarySupplyRoofHandler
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

/-- Book number k is played on a board with k+1 permanent boundaries.
The command clock includes the four commands already issued. -/
def dispatch (k : Nat) (cursorCode objectsCode fallback : Program 3) :=
  Positive.FirstCut.run (Selector.route k cursorCode objectsCode fallback)

def clockAt (i : Term n) := Term.unary .succ (.unary .succ (.unary .succ (.unary .succ i)))

def readAt (k : Nat) (driver op : Program 3) (g i : Term n) :=
  Term.ternary op (clockAt i) (regs (k+1) driver g (clockAt i)) g

def request (path : Reach (Theory.Compile.TowerReplay.start k) bs
      (witnessSite α υ depth nums child Γ))
    (atPC : Proof Δ (.eq (readAt k (dispatch k cursorCode objectsCode fallback) cursorCode g i)
      (code (witnessSite α υ depth nums child Γ)))) :
    let driver := dispatch k cursorCode objectsCode fallback
    let env := readAt k driver objectsCode g i
    Proof Δ (.eq (inputAt (k+1) driver g (clockAt i))
      (askDraw (Permanent.roof (Env.get env (.numeral υ))))) := by
  let driver := dispatch k cursorCode objectsCode fallback
  let reg := regs (k+1) driver g (clockAt i)
  have tail := continueAt (Δ := Δ) (Selector.route k cursorCode objectsCode fallback) i reg g
  have cmd := tail.eqTrans (Selector.selected (P := cursorCode) (i := clockAt i)
    (z := reg) (g := g) path atPC objectsCode fallback)
  have U := mapTwo getDefault (Proof.refl (readAt k driver objectsCode g i))
    (Proof.conjLeft (Command.readIndices atPC))
  exact cmd.eqTrans (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _)
    (mapTwo .nodeCode (.refl _) U)))

def entered (k α υ depth : Nat) (Γ : Aux.Ctx) (pc env y : Term n) :=
  let next := TreeScan.push y env
  Formula.conj (Internal.lower (size next) (.numeral (depth+1)))
    (.conj (Theory.Compile.TowerReplay.ready k (TreeScan.lhs pc)
      (val (Source.Quote.contextP (higherBody α υ :: Γ.map Aux.F.lift))) (size next))
    (.conj (.eq (Env.get next .zero) y)
    (.conj (.eq (Env.get next (.numeral (α+1))) (Env.get env (.numeral α)))
      (.eq (Env.get next (.numeral (υ+1))) (Env.get env (.numeral υ))))))

def enter (y : Term n) (path : Reach (Theory.Compile.TowerReplay.start k) bs
      (witnessSite α υ depth nums child Γ))
    (atPC : Proof Δ (.eq pc (code (witnessSite α υ depth nums child Γ))))
    (room : Proof Δ (Internal.lower (size env) (.numeral depth))) :
    Proof Δ (entered k α υ depth Γ pc env y) := by
  have next := Selector.enterObject y path atPC room
  exact .conjIntro (.conjLeft next) (.conjIntro (.conjRight next)
    (.conjIntro (Env.first _ _) (.conjIntro (Env.next _ _ _) (Env.next _ _ _))))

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
