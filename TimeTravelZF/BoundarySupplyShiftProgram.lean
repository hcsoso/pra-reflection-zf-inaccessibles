import TimeTravelZF.BoundarySupplyNested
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

namespace Copy

open Track.Batch (packet images)

def offset (k : Nat) (T : Term n) :=
  Term.binary .sub (Travel.width (Annotation.page T)) (.numeral k)

def subtract (k : Nat) (a : Term n) :
    Proof Δ (.eq (.binary .sub (.binary .add (.numeral k) a) (.numeral k)) a) := by
  induction k with
  | zero => exact (subZero _).eqTrans (zeroAdd _)
  | succ k ih =>
    exact (mapTwo .sub (succAdd (.numeral k) a) (.refl (.numeral (k+1)))).eqTrans
      ((subBoth _ _).eqTrans ih)

def offsetEq (eq : Proof Δ (.eq (Annotation.page t) (Prefix.Check.body k v))) :
    Proof Δ (.eq (offset k t) (Merge.count v)) := by
  have ds := (mapOne .leftCode eq).eqTrans (pairFields.left _ _)
  have len := (pageSize ds).eqTrans (Permanent.widthEq k v)
  exact (mapTwo .sub len (.refl _)).eqTrans (subtract _ _)

/-- Only the two packets are read. In particular the ordinary-dot offset
is obtained by removing the permanent boundaries from the page width. -/
def recode (k : Nat) (t r m d h : Term n) :=
  let x := Term.binary (Machine.Trip.shift k) (keyDot t) d
  let z := Term.binary (Machine.Trip.shift k) (markDot t) d
  let c := Term.binary lesser (Travel.credit (keyData t)) h
  let key := roof (Travel.stamp (keyData t)) c
    (.binary (Machine.Trip.slots k) (Travel.history (keyData t)) d)
  let mark := roof (Travel.stamp (markData t)) c
    (.binary (Machine.Trip.slots k) (Travel.history (markData t)) d)
  let note := Annotation.encode x z (Annotation.origin t) key mark (Annotation.page t)
    (Annotation.pivot t) (counter t) (Annotation.left t) (Annotation.frame t) (Annotation.deps t)
  packet note r (.binary (Machine.Trip.slots k) m d)

def rewritePacket (k : Nat) (outer inner : Term n) :=
  recode k (noteAt inner) (refAt inner) (images inner) (offset k (noteAt outer))
    (.unary .pred (Travel.credit (keyData (noteAt outer))))

def copyCode (k : Nat) : Program 2 := Inputs.Test.term (rewritePacket k (.var 0) (.var 1))

set_option maxHeartbeats 800000 in
def copyEq (k : Nat) (outer inner : Term n) :
    Proof Δ (.eq (.binary (copyCode k) outer inner) (rewritePacket k outer inner)) := by
  have eq := Inputs.Test.termEq (Δ := Δ) (args outer inner) (rewritePacket k (.var 0) (.var 1))
  simp only [rewritePacket,recode,packet,images,refAt,noteAt,offset,Annotation.encode,Annotation.page,
    Annotation.pivot,Annotation.frame,Annotation.deps,Annotation.left,Annotation.origin,counter,
    keyDot,markDot,keyData,markData,Travel.width,Travel.history,Travel.credit,Travel.stamp,roof,
    size,fst,snd,pair,args,Term.subst_unary,Term.subst_binary,Term.subst_one,History.numberSubst,
    Term.subst,Fin.cases_zero] at eq
  exact eq

def recodeEq (k : Nat) (v q r m : Term n)
    (offset : Proof Δ (.eq d (Merge.count v)))
    (cap : Proof Δ (.eq h (Merge.cap q)))
    (key : Proof Δ (.eq (keyData t) (roof A c C)))
    (mark : Proof Δ (.eq (markData t) (roof B c D))) :
    Proof Δ (.eq (recode k t r m d h)
      (packet (packetNote k v q t A B c C D) r (translated k v m))) := by
  have credit := mapTwo lesser (leftField (rightField (rightField key))) cap
  have first := mapTwo .pairCode (Proof.refl .one) (mapTwo .pairCode (leftField (rightField key))
    (mapTwo .pairCode credit (mapTwo (Machine.Trip.slots k)
      (rightField (rightField (rightField key))) offset)))
  have second := mapTwo .pairCode (Proof.refl .one) (mapTwo .pairCode (leftField (rightField mark))
    (mapTwo .pairCode credit (mapTwo (Machine.Trip.slots k)
      (rightField (rightField (rightField mark))) offset)))
  exact mapTwo .pairCode (mapTwo .pairCode (mapTwo (Machine.Trip.shift k) (.refl _) offset)
    (mapTwo .pairCode (mapTwo (Machine.Trip.shift k) (.refl _) offset)
      (mapTwo .pairCode (.refl _) (mapTwo .pairCode first (mapTwo .pairCode second (.refl _))))))
    (mapTwo .pairCode (.refl _) (mapTwo (Machine.Trip.slots k) (.refl _) offset))

def five (t r m d h : Term n) : Fin 5 → Term n :=
  Fin.cases t (Fin.cases r (Fin.cases m (Fin.cases d (Fin.cases h Fin.elim0))))

def recoder (k : Nat) : Program 5 :=
  Inputs.Test.term (recode k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))

def recoderEq (k : Nat) (t r m d h : Term n) :
    Proof Δ (.eq (.app (recoder k) (five t r m d h)) (recode k t r m d h)) := by
  have eq := Inputs.Test.termEq (Δ := Δ) (five t r m d h)
    (recode k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))
  simp only [recode,packet,Annotation.encode,Annotation.page,Annotation.pivot,Annotation.frame,
    Annotation.deps,Annotation.left,Annotation.origin,counter,keyDot,markDot,keyData,markData,
    Travel.history,Travel.credit,Travel.stamp,roof,fst,snd,pair,five,Term.subst_unary,
    Term.subst_binary,Term.subst_one,Term.subst,Fin.cases_zero] at eq
  exact eq

def unpackEq (k : Nat) (t r m d h : Term n) :
    let z := packet t r m
    Proof Δ (.eq (recode k (noteAt z) (refAt z) (images z) d h) (recode k t r m d h)) := by
  let z := packet t r m
  have key : Proof Δ (.eq (noteAt z) t) := pairFields.left _ _
  have ref : Proof Δ (.eq (refAt z) r) := leftField (pairFields.right _ _)
  have img : Proof Δ (.eq (images z) m) := rightField (pairFields.right _ _)
  have move : Proof Δ (.eq (.app (recoder k) (five (noteAt z) (refAt z) (images z) d h))
      (.app (recoder k) (five t r m d h))) :=
    Proof.replaceArgs (f := recoder k) (.refl _) (Annotation.consEq key (Annotation.consEq ref
      (Annotation.consEq img (fun _ => .refl _))))
  exact (recoderEq _ _ _ _ _ _).symmEq.eqTrans (move.eqTrans (recoderEq _ _ _ _ _ _))

end Copy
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
