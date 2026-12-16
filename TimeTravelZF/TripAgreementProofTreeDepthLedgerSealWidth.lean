import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealMatchTrip

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}
namespace Seal.WidthCheck

def sized (g a : Term n) := Formula.conj
  (Travel.slot g (Travel.stamp a) (Env.get g (Travel.stamp a)))
  (.eq (size (history a)) (width (Env.get g (Travel.stamp a))))

def give (hit : Proof Δ (Travel.slot g (Travel.stamp a) u))
    (len : Proof Δ (.eq (size (history a)) (width u))) : Proof Δ (sized g a) := by
  have e := (Inputs.value hit).symmEq
  exact .conjIntro (hit.eqTrans (mapOne .succ e))
    (len.eqTrans (mapOne Lists.size (mapOne .leftCode e)))

def read (ok : Proof Δ (sized g a)) (hit : Proof Δ (Travel.slot g (Travel.stamp a) u)) :
    Proof Δ (.eq (size (history a)) (width u)) :=
  (Proof.conjRight ok).eqTrans (mapOne Lists.size (mapOne .leftCode (Inputs.value hit)))

def schema : Formula 2 := sized (.var 1) (.var 0)
theorem free : QuantifierFree schema := .conj (.eq _ _) (.eq _ _)
theorem inst (g a : Term n) : schema.subst (Path.binaryArgs a g) = sized g a := by
  simp only [schema,sized,Travel.slot,Travel.stamp,Env.get,history,width,size,fst,snd,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst]
  all_goals rfl

def points (g d : Term n) := Entries.allAt (Test.code schema) d g
def emit (h : Proof Δ (sized g a)) : Proof Δ (Entries.valid (Test.code schema) g a) := by
  rw [← inst] at h
  exact (Test.correct _ free).give h
def decode (h : Proof Δ (Entries.valid (Test.code schema) g a)) : Proof Δ (sized g a) := by
  rw [← inst]
  exact (Test.correct _ free).take h
def get (h : Proof Δ (points g d)) (hit : Proof Δ (Travel.slot d i a)) :
    Proof Δ (sized g a) := decode (Entries.get h hit)

def pageSchema : Formula 2 := points (.var 1) (fst (.var 0))
theorem pageFree : QuantifierFree pageSchema := .eq _ _
theorem pageInst (g u : Term n) : pageSchema.subst (Path.binaryArgs u g) = points g (fst u) := by
  simp only [pageSchema,points,Entries.allAt,Inputs.passes,Inputs.bad,size,pair,fst,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst]
  all_goals rfl

def pages (g : Term n) := Entries.allAt (Test.code pageSchema) g g
def valid (s : Term n) := Formula.conj (points (fst s) (dots s)) (pages (fst s))
def emitPage (h : Proof Δ (points g (fst u))) :
    Proof Δ (Entries.valid (Test.code pageSchema) g u) := by
  rw [← pageInst] at h
  exact (Test.correct _ pageFree).give h
def decodePage (h : Proof Δ (Entries.valid (Test.code pageSchema) g u)) :
    Proof Δ (points g (fst u)) := by
  rw [← pageInst]
  exact (Test.correct _ pageFree).take h

def reindex {q : Program 2} (ar : Proof Δ (.eq h g)) (ds : Proof Δ (.eq b a))
    (ok : Proof Δ (Entries.allAt q a g)) : Proof Δ (Entries.allAt q b h) :=
  (mapTwo (Inputs.check (Entries.step q)) (mapOne Lists.size ds)
    (mapTwo .pairCode ds ar)).eqTrans ok

def transfer (ds : Proof Δ (.eq (dots t) (dots s))) (ar : Proof Δ (.eq (fst t) (fst s)))
    (ok : Proof Δ (valid s)) : Proof Δ (valid t) :=
  .conjIntro (reindex ar ds (.conjLeft ok)) (reindex ar ar (.conjRight ok))

def move (e : Proof Δ (.eq t s)) (h : Proof Δ (valid s)) : Proof Δ (valid t) :=
  transfer (mapOne .leftCode (mapOne .rightCode e)) (mapOne .leftCode e) h

def grow (u : Term n) (ok : Proof Δ (points g d)) : Proof Δ (points (snoc g u) d) := by
  refine Entries.move ok ?_
  intro Γ x hx
  have old := decode hx
  exact emit (give (Birth.keep _ (.conjLeft old)) (.conjRight old))

def save (ok : Proof Δ (valid s)) : Proof Δ (pages (snoc (fst s) (snd s))) := by
  refine Entries.append (Entries.move (.conjRight ok) ?_) (emitPage (grow _ (.conjLeft ok)))
  intro Γ x hx
  exact emitPage (grow _ (decodePage hx))

def create (N s x : Term n) : Proof Δ (sized (snoc (fst s) (snd s)) (newborn N s x)) := by
  let a := newborn N s x
  have time : Proof Δ (.eq (Travel.stamp a) (size (fst s))) :=
    (mapOne .leftCode (pairFields.right _ _)).eqTrans (pairFields.left _ _)
  have hist : Proof Δ (.eq (history a) (indices (count s))) :=
    (mapOne .rightCode ((mapOne .rightCode (pairFields.right _ _)).eqTrans
      (pairFields.right _ _))).eqTrans (pairFields.right _ _)
  exact give ((mapTwo Lists.lookup (.refl _) time).eqTrans (last _ (snd s)))
    ((mapOne Lists.size hist).eqTrans (rangeSize _))

def birth (N x : Term n) (h : Proof Δ (valid s)) : Proof Δ (valid (born N s x)) :=
  .conjIntro (reindex (Birth.archive _ _ _) (Birth.list _ _ _)
    (Entries.append (grow _ (.conjLeft h)) (emit (create _ _ _))))
    (reindex (Birth.archive _ _ _) (Birth.archive _ _ _) (save h))

end Seal.WidthCheck
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
