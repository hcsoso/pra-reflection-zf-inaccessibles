import TimeTravelZF.BoundaryTablePackingLeaf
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

/-- The first component is the ordinary packet. The second records the
saved board, level, two birth times, credit and both histories. -/
def record (pkt u l A B c C D : Term n) :=
  pair pkt (pair (pair u (pair l A)) (pair (pair B c) (pair C D)))

/-- Only a zero continuation with the regularity frame may save a pinned
board. Its gate separately checks the exact candidate. -/
def pinRule (t u : Term n) :=
  Formula.imp (Formula.conj (.eq (Annotation.left t) .zero)
    (.eq (fst (Annotation.frame t)) .one)).neg (.eq (Command.pointer u) .zero)

def freePin (t : Term n) (h : Proof Δ (.eq (Command.pointer u) .zero)) :
    Proof Δ (pinRule t u) := .impIntro (PRA.under _ h)

def ordinaryPin (h : Proof Δ (pinRule t u)) (nz : Proof Δ (nonzeroTerm (Annotation.left t))) :
    Proof Δ (.eq (Command.pointer u) .zero) :=
  .impElim h (.impIntro (.impElim (PRA.under _ nz) (.conjLeft (.logical (.premise .zero)))))

def evidence (k : Nat) (N p b bound t r u l A B c C D : Term n) :=
  Formula.conj (Internal.lower bound (.unary .succ (Links.number r)))
    (.conj (.eq B (.unary .succ A))
    (.conj (ChoiceBatch.linked k N p b (keyDot t) (markDot t) u (Annotation.origin t) l A B c C D)
      (.conj (pinRule t u)
        (Internal.lower c (.unary .succ (required (sourceF r)))))))

def data (k : Nat) (N p b bound z : Term n) :=
  evidence k N p b bound (noteAt (fst z)) (refAt (fst z))
    (fst (fst (snd z))) (fst (snd (fst (snd z)))) (snd (snd (fst (snd z))))
    (fst (fst (snd (snd z)))) (snd (fst (snd (snd z))))
    (fst (snd (snd (snd z)))) (snd (snd (snd (snd z))))

def rule (k : Nat) (N table p b s log bound y q f x z : Term n) :=
  Formula.conj (Inputs.row ByTable.testAt (baseAt N table s log y q) f x (fst z))
    (.imp (.eq (hd f) (.numeral 8)) (data k N p b bound z))

def template (k : Nat) : Formula 12 :=
  rule k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11)

def args (N table p b s log bound y q f x z : Term n) : Fin 12 → Term n :=
  Fin.cases N (Fin.cases table (Fin.cases p (Fin.cases b (Fin.cases s (Fin.cases log (Fin.cases bound (Fin.cases y (Fin.cases q (Fin.cases f (Fin.cases x (Fin.cases z (Fin.elim0))))))))))))

theorem free (k : Nat) : QuantifierFree (template k) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .falsum | exact .eq _ _

theorem inst (k : Nat) (N table p b s log bound y q f x z : Term n) :
    (template k).subst (args N table p b s log bound y q f x z) = rule k N table p b s log bound y q f x z := by
  simp only [template,args,rule,Inputs.row,baseAt,data,evidence,pinRule,Formula.neg,Annotation.left,Annotation.frame,required,sourceF,noteAt,refAt,Links.number,
    keyDot,markDot,Annotation.origin,Internal.lower,ChoiceBatch.linked,companions,
    Return.ordinary,Return.same,mem,inBoard,dot,Command.pointer,Travel.slot,indices,
    width,controls,hd,fst,snd,pair,Formula.subst,
    Term.subst_unary,Term.subst_binary,Term.subst_zero,Term.subst_one,Term.numeral,
    Term.subst,Fin.cases_zero]
  all_goals rfl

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
