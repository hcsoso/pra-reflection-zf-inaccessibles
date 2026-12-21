import TimeTravelZF.CertificateTemplateFrame
import TimeTravelZF.CertificateClaimGenerator

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

namespace Selection
open Template (Row)
open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p j k : Term n}
set_option maxHeartbeats 1500000


def linksAt (i : Term n) := Term.unary linkP i
def frameAt (i : Term n) :=
  appCode (.numeral 2) (.numeral (program getDefault))
    (cons (.numeral frameBase) (cons (.unary Target.numerals i) .zero))
def entry (i : Term n) := equals (frameAt i) (.binary read i .zero)
def unfoldLinks (i : Term n) :
    Proof Δ (.eq (linksAt (.unary .succ i)) (Assembly.conj (entry i) (linksAt i))) := by
  let xs := Scan.slots i (linksAt i)
  have j : Proof Δ (.eq (.app (.proj 0) xs) i) := .equation (.proj 0 xs)
  have r : Proof Δ (.eq (.app (.proj 1) xs) (linksAt i)) := .equation (.proj 1 xs)
  have f := Assembly.binaryAt (program getDefault) (constantAt frameBase xs)
    (unaryComp Target.numerals _ xs j)
  have t := binaryComp read _ (.zero 2) xs j (.equation (.zero xs))
  exact (iterStep base linkStep i).eqTrans (wrapAt 2 (pairAt (wrapAt 1 (pairAt f t)) r))

def entryOk (w i : Term n) : Proof Δ (well (PairScope.pairWidth w) (entry i)) :=
  equalsOk (appTwo getDefault (PairScope.frameOk w) (numeralOk _ _))
    (readOk i (withinPrev (PairScope.room w)))

def castLinks (h : Proof Δ (checked p w g (linksAt i))) (e : Proof Δ (.eq i j)) :
    Proof Δ (checked p w g (linksAt j)) :=
  h.eqTrans (mapTwo .nodeCode (.refl w) (mapTwo .nodeCode (.refl g) (mapOne linkP e)))

def peel (ctx : Proof Δ (envOk (PairScope.pairWidth w) g))
    (h : Proof Δ (checked p (PairScope.pairWidth w) g (linksAt (.unary .succ i)))) :
    Proof Δ (checked (row (PairScope.pairWidth w) g (linksAt i) 4 p)
      (PairScope.pairWidth w) g (linksAt i)) :=
  rightRow ctx (PairScope.linksOk _ _) (a := entry i)
    (h.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (unfoldLinks i))))

def first (ctx : Proof Δ (envOk (PairScope.pairWidth w) g))
    (h : Row Δ (PairScope.pairWidth w) g (linksAt (.unary .succ i))) :
    Row Δ (PairScope.pairWidth w) g (entry i) :=
  ⟨_,leftRow ctx (entryOk w i) (h.cast (unfoldLinks i)).check⟩

end Selection
end TimeTravelZF.Arithmetic.Certificate.ClaimCode