import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterLookupHead
import TimeTravelZF.CertificateSessionMinimumSeedNumberMigrationQuoteCompile
import TimeTravelZF.CertificateSessionMinimumSeedScannerEither
import TimeTravelZF.CertificateSessionMinimumSeedSwitchLoop
import TimeTravelZF.CertificateSessionMinimumSeedScannerGenerator
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel.Agreement hiding project
open Uniform.Fields.SeedScanner
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Template (Row HistoryRow)
open Template.Standard (Admissible)
open Pattern (Slots)
open MinimumFold.Pack (Expressible)
open MinimumFold.Pack.ContextCode
open Uniform (hypotheses)
variable {n m d : Nat} {Δ : List (Formula n)} {Γ : List (Formula 2)}
variable {w g a b c x y z : Term 2} {L : HistoryInduction.Language}
set_option maxHeartbeats 450000
set_option maxRecDepth 7500
set_option pp.maxSteps 130
open TreeScan.Travel (size cat catNil)
open CompileTerm.Checked.Cursor (post state subState preNil atTail atHead splitPost atEnd)
variable {i t : Term n}
open TreeScan.Travel.Inputs.Test (termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {e p q r u v : Term n}
open TreeScan.Travel (fst snd pair)
open MinimumFold.Pack (bind)
open PathFold.Packed
open Loop (X I)
open TreeScan.Travel.Inputs
open TreeScan.Travel (Law catCons)
open Scan.MP
open Stopping
open Uniform.Fields.SeedScanner.Quote (Link)
open SourceProgram.Checked.AllowanceRead (target)
open Safe (apply3)

namespace Lookup
open Evaluation (Ready good start val)
open Safe (hit)
open Indexed (fetch W)
open TupleCode (rest)
open Sequence (headEq restEq)
variable {x y z a b c d w g : Term n}
set_option maxHeartbeats 170000

def flag (p m : Term n) := Term.binary different (key m) (Route.follow p (val (params m)))
def branch (d m q : Term n) := RootCode.guardTerm (flag (TupleCode.first d) m)
  (tailCode (TupleCode.first d) (rest d) (params m) q) (headCode d m)
def pick := Test.term (branch (.var (n := 3) 0) (.var 1) (.var 2))
def step := pick.apply₃ Indexed.X W (fetch Target.raw W)
def code (d m : Term n) := Term.binary (Indexed.scan step) d m
theorem tailSub (σ : Fin n → Term m) :
    (tailCode p t z q).subst σ = tailCode (p.subst σ) (t.subst σ) (z.subst σ) (q.subst σ) := by
  unfold tailCode
  simp only [Term.subst]
  congr 1
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)))) i <;> rfl

def choose (d m q : Term n) :
    Proof Δ (.eq (.ternary pick d m q) (branch d m q)) := by
  have h := termEq (Δ := Δ) (Safe.args3 d m q)
    (branch (.var 0) (.var 1) (.var 2))
  simp only [branch,flag,TupleCode.first,rest,RootCode.guardTerm,tailSub,headCode,params,key,
    val,fst,snd,Route.follow,Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst] at h
  exact h
variable {m : Term n}
def part (p t m : Term n) :
    Proof Δ (.eq (code (cons p t) m)
      (RootCode.guardTerm (flag p m) (tailCode p t (params m) (code t m)) (headCode (cons p t) m))) := by
  let d := cons p t
  have e := (unfoldAt step d m (Δ := Δ)).eqTrans
    ((ternaryComp pick _ _ _ _ (sourceAt step d m) (depthAt _ _ _)
      (Translation.fromTail step p t m)).eqTrans (choose _ _ _))
  have j : Proof Δ (.eq d (cons p t)) := .refl _
  have v := mapTwo different (.refl (key m)) (mapTwo Route.travel (headEq j) (.refl (val (params m))))
  have a : Proof Δ (.eq (tailCode (TupleCode.first d) (rest d) (params m) (code t m))
      (tailCode p t (params m) (code t m))) := by
    refine Proof.replaceArgs (.refl _) ?_
    exact Fin.cases (headEq j) (Fin.cases (restEq j) (Fin.cases (.refl _) (Fin.cases (.refl _)
      (fun i => Fin.elim0 i))))
  exact e.eqTrans (mapThree RootCode.guardP v a (.refl _))

def law (d m : Term n) := Formula.imp (input m) (.imp (occurs d (val (params m)) (key m))
  (checkedAt d (params m) (code d m)))
theorem lawSub (d m : Term n) :
    (law (.var 0) (.var 1)).subst (slots d m) = law d m := by
  simp only [law,occurs,Formula.neg,Route.all,pair,checkedAt,output,index,Safe.Bundle.subHit,
    code,input,Evaluation.start,Evaluation.good,checked,seq,expression,symbolOk,envOk,cons,Evaluation.eval,
      apply3,appCode,equals,Evaluation.width,Evaluation.ctx,Evaluation.node,Evaluation.left,
      Evaluation.right,Evaluation.root,val,Evaluation.base,params,key,fst,snd,
      SourceProgram.Checked.AllowanceRead.target,Formula.subst,Term.subst_binary,
      Term.subst_unary,Term.subst_zero,Term.subst_one,numberSubst,Term.subst]
  rfl

def prove (d m : Term n) : Proof Δ (law d m) := by
  refine AnswerCode.Route.Plan.inductionOn law ?_ lawSub ?_ ?_ d m
  · exact .imp (.conj (.conj (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _)
      (.conj (.eq _ _) (.eq _ _))))) (.eq _ _)) (.eq _ _)) (.imp (.imp (.eq _ _) .falsum) (.eq _ _))
  · intro j Γ m
    exact .impIntro (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (Route.allNil different _))))
  · intro j Γ p t m ih
    let U := input m
    let V := occurs (cons p t) (val (params m)) (key m)
    let D := Formula.eq (flag p m) .one
    have h : Proof (V :: U :: Γ) U := .logical (.premise (.succ .zero))
    refine .impIntro (.impIntro (casesOf (P := D) (Q := D.neg)
      (.impIntro (.logical (.premise .zero))) ?_ ?_))
    · have u : Proof (D :: V :: U :: Γ) D := .logical (.premise .zero)
      have l : Proof (D :: V :: U :: Γ) (occurs t (val (params m)) (key m)) := by
        refine .impIntro (.impElim (.logical (.premise (.succ (.succ .zero)))) ?_)
        exact Route.insert different ((Route.point different _ _).eqTrans (PRA.under _ u))
          (.logical (.premise .zero))
      have pr := (PRA.under D ((PRA.under V (PRA.under U ih)).impElim h)).impElim l
      exact (mapOne (course Base.proofStep) ((part _ _ _).eqTrans (RootCode.yes _ _ u))).eqTrans
        (hitTail p (PRA.under _ h.conjLeft.conjLeft) pr)
    · have u : Proof (D.neg :: V :: U :: Γ) D.neg := .logical (.premise .zero)
      have l : Proof (D.neg :: V :: U :: Γ) (.eq (key m) (Route.follow p (val (params m)))) :=
        .impElim (.peirce (B := .falsum)) (.impIntro (.absurd (.impElim (PRA.under _ u)
          (unequal (.logical (.premise .zero))))))
      exact (mapOne (course Base.proofStep) ((part _ _ _).eqTrans (RootCode.no _ _ u))).eqTrans
        (hitHead (PRA.under _ h) l)
end Lookup
namespace Lookup
open Evaluation (Ready good start val)
open Safe (hit)
open Indexed (fetch W)
open TupleCode (rest)
open Sequence (headEq restEq)
variable {x y z a b c d w g : Term n}
set_option maxHeartbeats 170000

def locate (h : Ready Δ w g a b c) (d : Term n) (sym : Proof Δ (symbolOk (.numeral 3) e))
    (r : Row Δ w g (Evaluation.eval e a b c t)) (same : Proof Δ (.eq a (target x)))
    (mem : Proof Δ (occurs d t x)) :
    Row Δ w g (hit (index d e) a b c) := by
  let m := pair x (Evaluation.bundle w g a b c e t r.code)
  let z := params m
  have hk : Proof Δ (.eq (key m) x) := pairFields.left _ _
  have hz : Proof Δ (.eq z (Evaluation.bundle w g a b c e t r.code)) := pairFields.right _ _
  let l := pair (pair w g) (pair a b)
  let k := pair (pair c e) (pair t r.code)
  have L := (mapOne .leftCode hz).eqTrans (pairFields.left l k)
  have R := (mapOne .rightCode hz).eqTrans (pairFields.right l k)
  have P := (mapOne .leftCode L).eqTrans (pairFields.left _ _)
  have Q := (mapOne .rightCode L).eqTrans (pairFields.right _ _)
  have S := (mapOne .leftCode R).eqTrans (pairFields.left _ _)
  have T := (mapOne .rightCode R).eqTrans (pairFields.right _ _)
  have H0 : Proof Δ (.eq (Evaluation.width z) w) :=
    (mapOne .leftCode P).eqTrans (pairFields.left _ _)
  have H1 : Proof Δ (.eq (Evaluation.ctx z) g) :=
    (mapOne .rightCode P).eqTrans (pairFields.right _ _)
  have H2 : Proof Δ (.eq (Evaluation.node z) a) :=
    (mapOne .leftCode Q).eqTrans (pairFields.left _ _)
  have H3 : Proof Δ (.eq (Evaluation.left z) b) :=
    (mapOne .rightCode Q).eqTrans (pairFields.right _ _)
  have H4 : Proof Δ (.eq (Evaluation.right z) c) :=
    (mapOne .leftCode S).eqTrans (pairFields.left _ _)
  have H5 : Proof Δ (.eq (Evaluation.root z) e) :=
    (mapOne .rightCode S).eqTrans (pairFields.right _ _)
  have H6 : Proof Δ (.eq (val z) t) :=
    (mapOne .leftCode T).eqTrans (pairFields.left _ _)
  have H7 : Proof Δ (.eq (Evaluation.base z) r.code) :=
    (mapOne .rightCode T).eqTrans (pairFields.right _ _)
  have G : Proof Δ (Evaluation.good z) := by
    exact .conjIntro ((mapTwo Context.valid H1 H0).eqTrans h.ctx)
      (.conjIntro ((mapTwo Expression.valid H2 H0).eqTrans h.node)
        (.conjIntro ((mapTwo Expression.valid H3 H0).eqTrans h.left)
          (.conjIntro ((mapTwo Expression.valid H4 H0).eqTrans h.right)
            ((mapTwo Symbol.valid H5 (.refl _)).eqTrans sym))))
  have v : Proof Δ (start z) := .conjIntro G ((mapOne (course Base.proofStep) H7).eqTrans
    (r.check.eqTrans (mapTwo .nodeCode H0 (mapTwo .nodeCode H1 (Evaluation.transport H2 H3 H4 H5 H6))).symmEq))

  have i : Proof Δ (input m) := .conjIntro v (H2.eqTrans
    (same.eqTrans (mapOne Target.numerals hk.symmEq)))
  have j : Proof Δ (occurs d (val z) (key m)) := .impIntro
    (.impElim (PRA.under _ mem) (Route.transport different (.refl _) (PRA.under _
      (mapTwo .pairCode hk.symmEq H6.symmEq)) (.logical (.premise .zero))))
  have u := ((prove d m).impElim i).impElim j
  exact ⟨_,u.eqTrans (mapTwo .nodeCode H0 (mapTwo .nodeCode H1
    (Safe.Bundle.mapHit (mapTwo PathCode.index (.refl _) H5) H2 H3 H4)))⟩
end Lookup

namespace Positive
open Safe (hit)
variable {x y z a b c d w g e : Term n}
def hitAt (h : Proof Δ (TreeSyntax.ok e)) (ctx : Proof Δ (envOk w g))
    (hb : Proof Δ (expression w b)) (hc : Proof Δ (expression w c))
    (mem : Proof Δ (Lookup.occurs (Route.paths (Evaluation.lower e)) (Evaluation.lower e) x)) :
    Row Δ w g (hit (PathCode.table e) (target x) b c) := by
  have s := TreeSyntax.recognized h
  have r : Evaluation.Ready Δ w g (target x) b c := ⟨ctx,numeralOk _ _,hb,hc⟩
  let v := Evaluation.startAt r s (Verify.apply ctx h)
  let k := Lookup.locate r _ (SeedSymbols.start s) v (.refl _) mem
  exact k.cast (Safe.Bundle.mapHit (mapTwo PathCode.index (Evaluation.pathsEq _).symmEq (.refl _))
    (.refl _) (.refl _) (.refl _))
end Positive
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer