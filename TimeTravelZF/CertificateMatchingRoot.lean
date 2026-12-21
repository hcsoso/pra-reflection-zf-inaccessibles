import TimeTravelZF.CertificateMatchingTable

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


def pathAt (i d : Term n) :
    Proof Δ (.eq (.binary path i d) (Path.drop i (cons .zero d))) := by
  let A := Formula.eq (.binary path (.var 0) (rise d))
    (Path.drop (.var 0) (cons .zero (rise d)))
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Path.drop,cons,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact (startEq _).eqTrans (Path.dropZero _).symmEq
    · simp only [A,Path.drop,cons,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro ((nextEq _ _).eqTrans
        ((Path.unaryMove .rightCode (.logical (.premise .zero))).eqTrans (Path.dropNext _ _).symmEq))
  simpa only [A,Path.drop,cons,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i h

def readAt (i d : Term n) :
    Proof Δ (.eq (.binary read i d) (Path.component i (cons .zero d))) :=
  (Path.readAt i d).eqTrans (Path.unaryMove .leftCode (pathAt i d))

def entryAt (i : Term n) :
    Proof Δ (.eq (Selection.entry i) (entry i (.numeral frameBase) Recover.fresh)) :=
  Template.pairMove 1 (.refl _) (readAt i .zero)

def tableAt (i : Term n) :
    Proof Δ (.eq (Selection.linksAt i) (linksAt (.numeral frameBase) Recover.fresh i)) := by
  let A := Formula.eq (Selection.linksAt (.var (n := n+1) 0))
    (linksAt (.numeral frameBase) Recover.fresh (.var 0))
  have h : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Selection.linksAt,linksAt,Recover.fresh,cons,Formula.instantiate,
        Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_ternary,numberSubst,
        Term.subst_zero,Term.subst,Fin.cases_zero]
      exact (iterBase base ClaimCode.linkStep).eqTrans (empty _ _).symmEq
    · simp only [A,Selection.linksAt,linksAt,Recover.fresh,cons,atSuccessor,
        Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_ternary,numberSubst,
        Term.subst_zero,Term.subst,Fin.cases_zero]
      exact .impIntro ((Selection.unfoldLinks _).eqTrans
        ((Template.pairMove 2 (entryAt _) (.logical (.premise .zero))).eqTrans
          (unfoldLinks _ _ _).symmEq))
  simpa only [A,Selection.linksAt,linksAt,Recover.fresh,cons,Formula.instantiate,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_ternary,numberSubst,
    Term.subst_zero,Term.subst,Fin.cases_zero] using Proof.allElim i h

end Matching
end TimeTravelZF.Arithmetic.Certificate.ClaimCode