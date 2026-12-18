import TimeTravelZF.BoundaryTableNestedTest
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

namespace TableCopy

namespace Nested
open Track.Batch (baseAt packet images)
open Annotation (consEq)
variable {bound v₀ : Term n}

def schema (k : Nat) : Formula 13 := evidence k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12)
def values (N p b bound t r u l A B c C D : Term n) : Fin 13 → Term n :=
  Fin.cases N (Fin.cases p (Fin.cases b (Fin.cases bound (Fin.cases t (Fin.cases r (Fin.cases u (Fin.cases l (Fin.cases A (Fin.cases B (Fin.cases c (Fin.cases C (Fin.cases D (Fin.elim0)))))))))))))

theorem basic (k : Nat) : QuantifierFree (schema k) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .falsum | exact .eq _ _

theorem substitution (k : Nat) (N p b bound t r u l A B c C D : Term n) :
    (schema k).subst (values N p b bound t r u l A B c C D) = evidence k N p b bound t r u l A B c C D := by
  simp only [schema,values,evidence,pinRule,Formula.neg,Annotation.left,Annotation.frame,required,sourceF,Links.number,keyDot,markDot,Annotation.origin,Internal.lower,
    ChoiceBatch.linked,companions,Return.ordinary,Return.same,mem,inBoard,dot,Command.pointer,
    Travel.slot,indices,width,controls,fst,snd,pair,Formula.subst,Term.subst_unary,Term.subst_binary,
    Term.subst_zero,Term.subst_one,Term.subst,Fin.cases_zero]
  all_goals rfl

def encodeData (m : Term n) (ok : Proof Δ (evidence k N p b bound t r u l A B c C D)) :
    Proof Δ (data k N p b bound (record (packet t r m) u l A B c C D)) := by
  have e := Proof.refl (Δ := Δ) (record (packet t r m) u l A B c C D)
  have pkt := Annotation.head e
  have left := Annotation.head (Annotation.tail e)
  have right := Annotation.tail (Annotation.tail e)
  have et := (Annotation.head pkt).symmEq
  have er := (Annotation.head (Annotation.tail pkt)).symmEq
  have eu := (Annotation.head left).symmEq
  have el := (Annotation.head (Annotation.tail left)).symmEq
  have eA := (Annotation.tail (Annotation.tail left)).symmEq
  have eB := (Annotation.head (Annotation.head right)).symmEq
  have ec := (Annotation.tail (Annotation.head right)).symmEq
  have eC := (Annotation.head (Annotation.tail right)).symmEq
  have eD := (Annotation.tail (Annotation.tail right)).symmEq
  unfold data
  rw [← substitution] at ok ⊢
  refine Annotation.transport (basic _) ?_ ok
  exact consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq et (consEq er (consEq eu (consEq el (consEq eA (consEq eB (consEq ec (consEq eC (consEq eD (fun i => Fin.elim0 i)))))))))))))

end Nested
end TableCopy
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
