import TimeTravelZF.BoundarySupplyCoverRoot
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

/-- The log index of a call also retrieves the indices of its children.
The constructor of the logical record fixes all three arrays being checked. -/
def condition (book dir j _u ctx xs ann kids : Term n) :=
  let slots := Env.get dir j
  Formula.conj (Travel.slot dir j slots) (covers book j ctx xs ann kids slots)

def template : Formula 8 :=
  condition (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)

theorem free : QuantifierFree template := by
  repeat' first | apply QuantifierFree.conj | exact .eq _ _

theorem instantiate (book dir j u ctx xs ann kids : Term n) :
    template.subst (Links.History.values book dir j u ctx xs ann kids) =
      condition book dir j u ctx xs ann kids := by
  simp only [template,Links.History.values,condition,Travel.slot,Env.get,covers,
    Inputs.aligned,size,Inputs.passes,Inputs.bad,Inputs.bundle,pair,Formula.subst,
    Term.subst_unary,Term.subst_binary,Term.subst_zero,Term.subst,Fin.cases_zero]
  rfl

def inspect : Program 2 := .comp (Inputs.Test.code template) Links.History.fields

def equation (book dir j orig ident u ctx xs ann kids : Term n) :
    Proof Δ (.eq (.binary inspect (item j orig ident u ctx xs ann kids) (pair book dir))
      (.app (Inputs.Test.code template) (Links.History.values book dir j u ctx xs ann kids))) := by
  let row := item j orig ident u ctx xs ann kids
  let ys : Fin 2 → Term n := Fin.cases row (Fin.cases (pair book dir) Fin.elim0)
  have data : Proof Δ (.eq (.app (.proj 0) ys) row) := .equation (.proj 0 ys)
  have base : Proof Δ (.eq (.app (.proj 1) ys) (pair book dir)) := .equation (.proj 1 ys)
  have rest := (unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _)
  have mid := (unaryComp .rightCode _ ys rest).eqTrans (pairFields.right _ _)
  have info := (unaryComp .rightCode _ ys mid).eqTrans (pairFields.right _ _)
  have entry := (unaryComp .leftCode _ ys info).eqTrans (pairFields.left _ _)
  have body := (unaryComp .rightCode _ ys entry).eqTrans (pairFields.right _ _)
  have lists := (unaryComp .rightCode _ ys body).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Inputs.Test.code template) (xs := argumentTerms ys Links.History.fields)
    (ys := Links.History.values book dir j u ctx xs ann kids) (.equation (.comp _ Links.History.fields ys)) ?_
  exact consEq ((unaryComp .leftCode _ ys base).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys base).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys entry).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys body).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys lists).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys lists).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .rightCode _ ys info).eqTrans (pairFields.right _ _))
      (fun i => Fin.elim0 i))))))))

def encode (orig ident : Term n) (h : Proof Δ (condition book dir j u ctx xs ann kids)) :
    Proof Δ (Entries.valid inspect (pair book dir) (item j orig ident u ctx xs ann kids)) := by
  rw [← instantiate] at h
  exact (equation _ _ _ _ _ _ _ _ _ _).eqTrans ((Inputs.Test.correct _ free).give h)



def decode (h : Proof Δ (Entries.valid inspect (pair book dir) (item j orig ident u ctx xs ann kids))) :
    Proof Δ (condition book dir j u ctx xs ann kids) := by
  rw [← instantiate]
  exact (Inputs.Test.correct _ free).take ((equation _ _ _ _ _ _ _ _ _ _).symmEq.eqTrans h)

def invariant (book dir log : Term n) :=
  Formula.conj (.eq (size log) (size dir)) (Entries.allAt inspect log (pair book dir))

def initial (book : Term n) : Proof Δ (invariant book .zero .zero) :=
  .conjIntro (.refl _) (Entries.nil _ _)

def retrieve (old : Proof Δ (invariant book dir log))
    (hit : Proof Δ (pointsTo log j f t r)) :
    Proof Δ (complete book t r (Env.get dir (Links.number r))) :=
  .conjRight (decode (Entries.get (.conjRight old) (.conjLeft (.conjRight hit))))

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
