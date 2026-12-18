import TimeTravelZF.BoundarySupplyDependencyRoot
import TimeTravelZF.LinkAppend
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

/-- The physical ledger uses the target of the reference verbatim.
Normalize the projections before applying the logical history rule. -/
def normalize (log t f ctx ann kids : Term n) :
    Proof Δ (.eq (Links.target t (reference log f ctx ann kids))
      (Links.History.item (size log) f (fixedPart t) (Annotation.page t)
        ctx (Annotation.deps t) ann kids)) := by
  have e := Proof.refl (Δ := Δ) (reference log f ctx ann kids)
  have e₁ := Annotation.tail e
  have e₂ := Annotation.tail e₁
  have e₃ := Annotation.tail e₂
  exact mapTwo .pairCode (Annotation.head e) (mapTwo .pairCode (Annotation.head e₁)
    (mapTwo .pairCode (.refl _) (mapTwo .pairCode
      (mapTwo .pairCode (.refl _) (mapTwo .pairCode (Annotation.head e₂)
        (mapTwo .pairCode (.refl _) (Annotation.head e₃)))) (Annotation.tail e₃))))

def transport (e : Proof Δ (.eq s log)) (old : Proof Δ (Links.History.consistent ledger log)) :
    Proof Δ (Links.History.consistent ledger s) := by
  have len := mapOne Lists.size e
  exact .conjIntro (len.eqTrans (.conjLeft old))
    ((mapTwo (Inputs.check (Entries.step Links.History.inspect)) len
      (mapTwo .pairCode e (mapTwo .pairCode (.refl ledger) e))).eqTrans (.conjRight old))

def extend (t f : Term n) (old : Proof Δ (Links.History.consistent ledger log))
    (live : Proof Δ (availableNow log ctx ann kids)) :
    Proof Δ (Links.History.consistent
      (Travel.snoc ledger (Ledger.entry (Annotation.page t) ctx (Annotation.deps t) ann))
      (OrdinaryCall.append log t (reference log f ctx ann kids))) := by
  have eq := normalize (Δ := Δ) log t f ctx ann kids
  exact transport (mapTwo Arithmetic.Program.Batch.extend (mapTwo .nodeCode eq (.refl .zero)) (.refl log))
    (Links.History.store _ _ _ _ old live)

/-- Keep the original cutoff when opening a saved context. -/
def strict (old : Proof Δ (Links.History.consistent ledger log))
    (hit : Proof Δ (pointsTo log j f t r)) :
    Proof Δ (.conj (Ledger.refers ledger t (Links.number r) (Links.context r) (notes r))
      (Links.linked log (Links.number r) (Links.context r) (notes r) (children r))) :=
  Links.History.decode (Entries.get (.conjRight old) (.conjLeft (.conjRight hit)))

def childNote (r h : Term n) := Inputs.pick (Links.context r) (notes r) (Exit.neg h)
def childRef (r h : Term n) := Inputs.pick (Links.context r) (children r) (Exit.neg h)

def request (old : Proof Δ (Links.History.consistent ledger log))
    (hit : Proof Δ (pointsTo log j f t r))
    (ask : Proof Δ (mem (Links.context r) (Exit.neg h))) :
    Proof Δ (pointsTo log (Links.number r) h (childNote r h) (childRef r h)) :=
  Links.choose (.conjRight (strict old hit)) ask

def register (old : Proof Δ (availableNow log ctx ann kids))
    (hit : Proof Δ (pointsTo log (size log) f t r)) :
    Proof Δ (availableNow log (TreeScan.push (Exit.neg f) ctx) (TreeScan.push t ann) (TreeScan.push r kids)) := by
  apply Inputs.extend old
  apply Links.encode
  apply Proof.impIntro
  apply PRA.under
  exact .conjIntro (.conjLeft hit) (.conjIntro (.conjLeft (.conjRight hit))
    (Links.join (Links.formulaEq (tailEq _ _)) (.conjRight (.conjRight hit))))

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
