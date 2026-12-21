import TimeTravelZF.CertificateMatchingRoot

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

namespace Matching
open Template (Row)
open TreeScan.Travel.Inputs (Test.termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {g p j k : Term n}
set_option maxHeartbeats 1500000

def castLinks (h : Proof Δ (checked p w g (linksAt x y i))) (e : Proof Δ (.eq i j)) :
    Proof Δ (checked p w g (linksAt x y j)) :=
  h.eqTrans (mapTwo .nodeCode (.refl w) (mapTwo .nodeCode (.refl g) (mapThree tableCode e (.refl x) (.refl y))))

def peel (ok : Proof Δ (args w x y)) (ctx : Proof Δ (envOk w g))
    (h : Proof Δ (checked p w g (linksAt x y (.unary .succ i)))) :
    Proof Δ (checked (row w g (linksAt x y i) 4 p)
      w g (linksAt x y i)) :=
  rightRow ctx (linksOk i ok) (a := entry i x y)
    (h.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (unfoldLinks i x y))))

def first (ok : Proof Δ (args w x y)) (ctx : Proof Δ (envOk w g))
    (h : Row Δ w g (linksAt x y (.unary .succ i))) :
    Row Δ w g (entry i x y) :=
  ⟨_,leftRow ctx (entryOk i ok) (h.cast (unfoldLinks i x y)).check⟩

end Matching
end TimeTravelZF.Arithmetic.Certificate.ClaimCode