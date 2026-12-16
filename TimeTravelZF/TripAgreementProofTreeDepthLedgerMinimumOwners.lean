import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumReceiver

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

namespace Minimum

def replaceOwner (c y : Term n) :=
  rewritten (tl (fst (hd c))) (fst (snd (hd c))) y c

def replaceCode : Program 2 := Test.term (replaceOwner (.var 0) (.var 1))

def replaceEq (c y : Term n) :
    Proof Δ (.eq (.binary replaceCode c y) (replaceOwner c y)) := by
  have eq := Test.termEq (Δ := Δ) (Path.binaryArgs c y) (replaceOwner (.var 0) (.var 1))
  refine eq.eqTrans ?_
  simp only [replaceOwner,rewritten,denialTree,Cert.header,node,neg,push,Term.numeral,packet,
    pointer,details,noteAt,refAt,images,hd,tl,fst,snd,pair,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Term.subst]
  exact .refl _

def replaceValid (y : Term n)
    (h : Proof Δ (Context.usable N p s log v (neg f) x c)) :
    Proof Δ (.eq (.binary replaceCode c y) (rewritten f x y c)) := by
  have hdr := (mapOne .leftCode (mapOne .pred (Proof.conjLeft (Proof.conjLeft h)))).eqTrans (headEq _ _)
  have fEq := (mapOne .rightCode (mapOne .pred (Annotation.head hdr))).eqTrans (tailEq _ _)
  have xEq := Annotation.head (Annotation.tail hdr)
  exact (replaceEq c y).eqTrans (mapTwo .nodeCode (mapTwo .pairCode
    (mapTwo .nodeCode (.refl _) fEq) (mapTwo .pairCode xEq (.refl _))) (.refl _))

def changeRow
    (h : Proof Δ (Context.usable N p s log v (neg f) x c))
    (new : Proof Δ (checked labels N p s log y (neg f) x (rewritten f x y c))) :
    Proof Δ (Inputs.row Context.test (Context.base N p s log y) (neg f) x
      (.binary replaceCode c y)) :=
  Inputs.change (.refl _) (.refl _) (replaceValid y h).symmEq
    (Context.give (Context.useExact (.conjLeft new)))

def moveEntry (A : F) (k : Term n)
    (rows : Proof Δ (Context.checks N p s log (frame w j) (contextAt A l) xs cs))
    (pos : Proof Δ (inRange (contextAt A l) i)) :
    Proof Δ (Inputs.row Context.test (Context.base N p s log (frame w k))
      (Env.get (contextAt A l) i) (Env.get xs i) (.binary replaceCode (Env.get cs i) (frame w k))) := by
  have old := Inputs.atRow rows pos
  refine casesOf (P := .eq i .zero) (Q := .eq i (.unary .succ (.unary .pred i))) (zeroCases i) ?_ ?_
  · have e : Proof (.eq i .zero :: Δ) (.eq i .zero) := assumeEq
    have tag := (mapTwo getDefault (Proof.refl (contextAt A l)) e).eqTrans (Env.first _ _)
    have h := Context.take (Inputs.change tag (.refl _) (.refl _) (PRA.under _ old))
    have call := liftReceiver A k (lowerReceiver A (Context.call h))
    exact Inputs.change tag.symmEq (.refl _) (.refl _) (changeRow h (fromCaller .zero call))
  · have e : Proof (.eq i (.unary .succ (.unary .pred i)) :: Δ)
        (.eq i (.unary .succ (.unary .pred i))) := assumeEq
    have bound := replaceBound (sizeContext A l) (mapOne .succ e) (PRA.under _ pos)
    have lt := replaceBound (predSucc l) (.refl _) (Birth.predLower bound)
    have tag := (mapTwo getDefault (Proof.refl (contextAt A l)) e).eqTrans (Inputs.value (entrySlot A lt))
    have h := Context.take (Inputs.change tag (.refl _) (.refl _) (PRA.under _ old))
    exact Inputs.change tag.symmEq (.refl _) (.refl _) (changeRow h (changeOwner A .zero k h))

def retag (cs w k : Term n) := mapped replaceCode cs (frame w k)

/-- The same list of formulas and physical records works at the next
owner. Rebuild only the proof leaves, in one primitive recursive map. -/
def moveRows (A : F) (k : Term n)
    (rows : Proof Δ (Context.checks N p s log (frame w j) (contextAt A l) xs cs)) :
    Proof Δ (Context.checks N p s log (frame w k) (contextAt A l) xs (retag cs w k)) := by
  have len := Proof.conjLeft (Proof.conjRight rows)
  have sz := Proof.conjRight ((sizeLaw replaceCode).prove (Δ := Δ) (sizeRules _) cs .zero (frame w k))
  refine Inputs.build (.conjLeft rows) (sz.eqTrans len) (.impIntro ?_)
  let ctx := contextAt A l
  let i := Inputs.witness (Inputs.inspect Context.test) (size ctx)
    (bundle (Context.base N p s log (frame w k)) ctx xs (retag cs w k))
  have h : Proof (inRange ctx i :: Δ) (inRange ctx i) := assumeEq
  have slot := Inputs.available (replaceBound (PRA.under _ len.symmEq) (.refl _) h)
  have tree := Inputs.value (mappedSlot replaceCode (frame w k) slot)
  exact Inputs.change (.refl _) (.refl _) tree.symmEq (moveEntry A k (PRA.under _ rows) h)

end Minimum

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
