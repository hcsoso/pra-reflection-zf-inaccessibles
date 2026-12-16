import TimeTravelZF.TripAgreementProofTreeDepthLedgerGraphCases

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

namespace Slots
open Cert.Vault.Correspondence (agreement)

def castRoot (e : Proof Δ (.eq g f))
    (h : Proof Δ (TreeCheck.ok labels s (node (header f x y z) a b))) :
    Proof Δ (TreeCheck.ok labels s (node (header g x y z) a b)) :=
  (mapTwo (paramCourse TreeCheck.step) (mapTwo .nodeCode (mapTwo .pairCode e (.refl _))
    (.refl _)) (.refl _)).eqTrans h

def shiftBound (e : Proof Δ (.eq i j)) (h : Proof Δ (Facts.live s i)) :
    Proof Δ (Facts.live s j) := replaceBound (.refl _) (mapOne .succ e) h

def point {i j : Nat} (e : Proof Δ (.eq (Facts.pt y (.numeral i)) (Facts.pt v (.numeral j))))
    (l : Proof Δ (.eq a (.numeral i))) (r : Proof Δ (.eq b (.numeral j))) :
    Proof Δ (.eq (Facts.pt y a) (Facts.pt v b)) :=
  (mapTwo getDefault (.refl _) l).eqTrans (e.eqTrans (mapTwo getDefault (.refl _) r.symmEq))

def pairLit (Δ : List (Formula n)) (idx i j : Nat) :=
  Encode.tag idx (Encode.join (numeralEquation (Δ := Δ) Encode.args i) (numeralEquation Encode.args j))

variable {i j a b : Nat}

def equal (l : Proof Δ (.eq (Facts.pt y (.numeral i)) (Facts.pt v (.numeral a))))
    (r : Proof Δ (.eq (Facts.pt y (.numeral j)) (Facts.pt v (.numeral b))))
    (old : Proof Δ (valid N p s log y (val (form (.eq i j))) x c))
    (h : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (TreeCheck.ok labels s (NumericLift.rebuild (.eq a b) v x c)) := by
  have tree := relabel (.refl _) (pairLit Δ 0 i j) (.refl _) old
  have root := Proof.conjLeft (TreeCheck.read tree h)
  have src := Proof.impElim (Proof.conjLeft root) (headEq _ _)
  have e := Facts.changeEq ((mapTwo getDefault (.refl _) (leftField 0 _ _)).eqTrans l)
    ((mapTwo getDefault (.refl _) (rightField 0 _ _)).eqTrans r) src
  exact castRoot (pairLit Δ 0 a b) (TreeCheck.leaf (by decide) (Facts.eqEntry _ e))

def member (l : Proof Δ (.eq (Facts.pt y (.numeral i)) (Facts.pt v (.numeral a))))
    (r : Proof Δ (.eq (Facts.pt y (.numeral j)) (Facts.pt v (.numeral b))))
    (old : Proof Δ (valid N p s log y (val (form (.mem i j))) x c))
    (h : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (TreeCheck.ok labels s (NumericLift.rebuild (.mem a b) v x c)) := by
  have tree := relabel (.refl _) (pairLit Δ 1 i j) (.refl _) old
  have root := Proof.conjRight (Proof.conjLeft (TreeCheck.read tree h))
  have src := Proof.impElim (Proof.conjLeft root) (headEq _ _)
  have dst := (mapTwo getDefault (.refl (Env.obj y)) (rightField 1 (.numeral i) (.numeral j))).eqTrans r
  have e := Facts.changeMember ((mapTwo getDefault (.refl _) (leftField 1 _ _)).eqTrans l)
    dst (Proof.conjRight src)
  exact castRoot (pairLit Δ 1 a b) (TreeCheck.leaf (by decide)
    (memberEntry (shiftBound dst (.conjLeft src)) e))

def roof (l : Proof Δ (.eq (Facts.pt y (.numeral i)) (Facts.pt v (.numeral a))))
    (old : Proof Δ (valid N p s log y (val (form (.roof i))) x c))
    (h : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (TreeCheck.ok labels s (NumericLift.rebuild (.roof a) v x c)) := by
  have tree := relabel (.refl _) (Encode.tag 3 (numeralEquation Encode.args i)) (.refl _) old
  have root := Proof.conjRight (Proof.conjLeft (TreeCheck.read tree h))
  have src := Proof.impElim (Proof.conjLeft (Proof.conjRight root)) (headEq _ _)
  have d := point l (tailEq (.numeral 3) _) (tailEq (.numeral 3) _)
  exact castRoot (Encode.tag 3 (numeralEquation Encode.args a)) (TreeCheck.leaf (by decide)
    (.conjIntro (inactive (by decide)) (.conjIntro (inactive (by decide))
      (.conjIntro (.impIntro (PRA.under _ (.conjIntro (shiftBound d (.conjLeft src))
        ((Proof.conjLeft (reflex s d)).symmEq.eqTrans (.conjRight src)))))
        (.conjIntro (inactive (by decide)) (inactive (by decide)))))))

def bank (l : Proof Δ (.eq (Facts.pt y (.numeral i)) (Facts.pt v (.numeral a))))
    (old : Proof Δ (valid N p s log y (val (form (.bank i))) x c))
    (h : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (TreeCheck.ok labels s (NumericLift.rebuild (.bank a) v x c)) := by
  have tree := relabel (.refl _) (Encode.tag 4 (numeralEquation Encode.args i)) (.refl _) old
  have root := Proof.conjRight (Proof.conjRight (Proof.conjLeft (TreeCheck.read tree h)))
  have src := Proof.impElim (Proof.conjLeft (Proof.conjRight root)) (headEq _ _)
  have d := point l (tailEq (.numeral 4) _) (tailEq (.numeral 4) _)
  exact castRoot (Encode.tag 4 (numeralEquation Encode.args a)) (TreeCheck.leaf (by decide)
    (.conjIntro (inactive (by decide)) (.conjIntro (inactive (by decide))
      (.conjIntro (inactive (by decide)) (.conjIntro (.impIntro (PRA.under _
        (.conjIntro (shiftBound d (.conjLeft src)) (moveTag (reflex s d) (.conjRight src)))))
        (inactive (by decide)))))))

def row {t u : Num} (l : Proof Δ (.eq (Facts.pt y (.numeral i)) (Facts.pt v (.numeral a))))
    (link : Proof Δ (agreement y v (val (form (.row t i))) (val (form (.row u a)))))
    (old : Proof Δ (valid N p s log y (val (form (.row t i))) x c))
    (h : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (TreeCheck.ok labels s (NumericLift.rebuild (.row u a) v x c)) := by
  have src := Encode.tag 5 (Encode.join (Encode.ident (Δ := Δ) (num t)) (numeralEquation Encode.args i))
  have dst := Encode.tag 5 (Encode.join (Encode.ident (Δ := Δ) (num u)) (numeralEquation Encode.args a))
  have tree := relabel (.refl _) src (.refl _) old
  have root := Proof.conjRight (Proof.conjRight (Proof.conjLeft (TreeCheck.read tree h)))
  have hit := Proof.impElim (Proof.conjRight (Proof.conjRight root)) (headEq _ _)
  have k := (tailEqOf (tailEqOf (NumericLift.castLink src dst link))).eqTrans (Facts.closeRow _ _ u)
  have e := Subject.change ((mapTwo getDefault (.refl _) (rightField 5 _ _)).eqTrans l) (.refl _) k hit
  exact castRoot dst (TreeCheck.leaf (by decide) (Facts.rowAt (a := u) (.refl _) e))
end Slots

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
