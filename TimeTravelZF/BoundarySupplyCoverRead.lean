import TimeTravelZF.BoundarySupplyCoverage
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

variable {col : Column}

def select (all : Proof Δ (Inputs.aligned (test col) (pair book j) ctx xs slots))
    (hit : Proof Δ (mem ctx (neg f))) :
    Proof Δ (verifies col book j f (Inputs.pick ctx xs (neg f)) (Inputs.pick ctx slots (neg f))) := by
  have got := decode (.conjRight (.conjRight (Inputs.select all hit)))
  have row := Proof.impElim got (headEq _ _)
  have rest := Proof.conjRight row
  have info := Proof.conjRight rest
  exact .conjIntro (.conjLeft row) (.conjIntro (.conjLeft rest)
    (.conjIntro ((Proof.conjLeft info).eqTrans (tailEq _ _)) (.conjRight info)))

def indexOf (R slots f : Term n) := Inputs.pick (Links.context R) slots (neg f)
def complete (book T R slots : Term n) :=
  covers book (Links.number R) (Links.context R) (Annotation.deps T) (notes R) (children R) slots

def read (all : Proof Δ (complete book T R slots))
    (hit : Proof Δ (mem (Links.context R) (neg f))) :
    let i := indexOf R slots f
    let z := Env.get book i
    Proof Δ (Travel.slot book i (chosenRow T R f
        (fst (snd (snd (fst z))))
        (snd (snd (snd (fst z))))
        (fst (fst (snd z)))
        (fst (snd (fst (snd z))))
        (snd (snd (fst (snd z))))
        (fst (fst (snd (snd z))))
        (snd (fst (snd (snd z))))
        (fst (snd (snd (snd z))))
        (snd (snd (snd (snd z)))))) := by
  let z := Env.get book (indexOf R slots f)
  have left := select (.conjLeft all) hit
  have mid := select (.conjLeft (.conjRight all)) hit
  have right := select (.conjRight (.conjRight all)) hit
  have info := Proof.conjRight left
  have data := Proof.conjRight info
  have a := Proof.conjRight (.conjRight (.conjRight mid))
  have b := Proof.conjRight (.conjRight (.conjRight right))
  refine (Proof.conjLeft left).eqTrans (mapOne .succ ((unpair z).symmEq.eqTrans ?_))
  exact mapTwo .pairCode (mapTwo .pairCode
    (mapTwo .pairCode (.conjLeft info) (mapTwo .pairCode (.conjLeft data) (.conjRight data)))
    (mapTwo .pairCode (mapTwo .pairCode a b) (.refl _))) (.refl _)

def empty (book j : Term n) : Proof Δ (covers book j .zero .zero .zero .zero .zero) :=
  .conjIntro (Inputs.initial _ _) (.conjIntro (Inputs.initial _ _) (Inputs.initial _ _))

def restrict (all : Proof Δ (covers book j ctx deps ann kids slots))
    (sub : Proof Δ (Travel.sub h ctx)) :
    Proof Δ (covers book j h (Reindex.subset ctx h deps) (Reindex.subset ctx h ann)
      (Reindex.subset ctx h kids) (Reindex.subset ctx h slots)) :=
  .conjIntro (Inputs.keep (.conjLeft all) sub) (.conjIntro
    (Inputs.keep (.conjLeft (.conjRight all)) sub) (Inputs.keep (.conjRight (.conjRight all)) sub))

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
