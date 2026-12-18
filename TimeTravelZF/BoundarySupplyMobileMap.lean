import TimeTravelZF.BoundarySupplyMobileCut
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

def copied (k : Nat) (z v q : Term n) :=
  let t := (fst (fst (snd (fst z))))
  datum (fst (fst (fst z))) (fst (snd (fst (fst z))))
    (Copy.payload k v t)
    (Copy.packetNote k v q t (snd (snd (fst (snd z))))
      (fst (fst (snd (snd z)))) (snd (fst (snd (snd z))))
      (fst (snd (snd (snd z)))) (snd (snd (snd (snd z)))))
    (snd (fst (snd (fst z)))) (fst (snd (snd (fst z))))
    (translated k v (snd (snd (snd (fst z))))) (fst (fst (snd z)))
    (fst (snd (fst (snd z)))) (snd (snd (fst (snd z)))) (fst (fst (snd (snd z))))
    (remaining (snd (fst (snd (snd z)))) q)
    (translated k v (fst (snd (snd (snd z)))))
    (translated k v (snd (snd (snd (snd z)))))

def transform (k : Nat) : Program 3 := Inputs.Test.term (copied k (.var 0) (.var 1) (.var 2))

set_option maxHeartbeats 1500000 in
def transformEq (k : Nat) (z v q : Term n) :
    Proof Δ (.eq (.ternary (transform k) z v q) (copied k z v q)) := by
  let σ : Fin 3 → Term n := Fin.cases z (Fin.cases v (Fin.cases q Fin.elim0))
  have eq := Inputs.Test.termEq (Δ := Δ) σ (copied k (.var 0) (.var 1) (.var 2))
  simp only [copied,datum,Copy.payload,Copy.packetNote,Copy.newKey,Merge.image,Merge.count,
    translated,remaining,Merge.cap,Return.credit,Travel.denial,Env.frozen,Mixed.frameFor,dest,Exit.branch,
    Annotation.encode,Annotation.origin,Annotation.page,Annotation.pivot,counter,Annotation.left,
    Annotation.frame,Annotation.deps,keyDot,markDot,roof,size,fst,snd,pair,σ,
    Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,
    Term.numeral,Term.subst,Fin.cases_zero] at eq
  exact eq

def shift (k : Nat) : Program 2 :=
  (transform k).apply₃ (.proj 0) (leftCode.apply₁ (.proj 1)) (rightCode.apply₁ (.proj 1))

def shiftEq (k : Nat) (z v q : Term n) :
    Proof Δ (.eq (.binary (shift k) z (pair v q)) (copied k z v q)) := by
  let ys := History.args z (pair v q)
  have row : Proof Δ (.eq (.app (.proj 0) ys) z) := .equation (.proj 0 ys)
  have data : Proof Δ (.eq (.app (.proj 1) ys) (pair v q)) := .equation (.proj 1 ys)
  exact (ternaryComp (transform k) _ _ _ ys row
    ((unaryComp .leftCode _ ys data).eqTrans (pairFields.left _ _))
    ((unaryComp .rightCode _ ys data).eqTrans (pairFields.right _ _))).eqTrans (transformEq _ _ _ _)

def image (k : Nat) (pool v q : Term n) := Travel.mapped (shift k) pool (pair v q)

def atSlot (k : Nat) (v q : Term n) (hit : Proof Δ (Travel.slot pool a z)) :
    Proof Δ (Travel.slot (image k pool v q) a (copied k z v q)) :=
  (Travel.mappedSlot _ _ hit).eqTrans (mapOne .succ (shiftEq _ _ _ _))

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
