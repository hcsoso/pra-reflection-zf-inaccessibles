import TimeTravelZF.CertificateSessionMinimumSeedProposalOuterStructural
import TimeTravelZF.CertificateSessionMinimumSeedProposalMainBatch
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

namespace Structural
open FixedLookup
open FixedLookup.NumberGate.LiteralPass (remainingThree)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session
open Dynamic.Session.Prune (branch)
open FixedBook (full)
open Slot (registerNode registerContext)
open Inaccessible.Induction.Transfer.Index (legacy)
open Script.Scan (nonzeroTerm)
open TreeScan (ctx argument)
variable {x y z l r a b u g : Term n} {S : Slot 2}
attribute [local irreducible] Arithmetic.Certificate.program
attribute [local irreducible] TreeScan.scan
set_option maxHeartbeats 250000

namespace Kind
variable (k : Kind)
def sourceLaw (x y z v : Term n) :=
  Formula.imp (.eq v x) (.imp (Lift.rises (flag k.needL) y)
    (.imp (Lift.rises (flag k.needR) z) (.imp (k.accepts x) (.eq (.ternary k.rule v y z) .one))))
def sourceProof (x y z v : Term n) : Proof [] (k.sourceLaw x y z v) := by
  let Γ := [k.accepts x,Lift.rises (flag k.needR) z,Lift.rises (flag k.needL) y,Formula.eq v x]
  have h : Proof Γ (.eq v x) := .logical (.premise (.succ (.succ (.succ .zero))))
  have p : Proof Γ (Lift.monotone k.rule x (flag k.needL) (flag k.needR) y z) :=
    PRA.under _ (PRA.under _ (PRA.under _ (PRA.under _ (k.monotone _ _ _ _ _))))
  exact .impIntro (.impIntro (.impIntro (.impIntro ((mapThree k.rule h (.refl _) (.refl _)).eqTrans
    (((p.impElim (.logical (.premise (.succ (.succ .zero))))).impElim
      (.logical (.premise (.succ .zero)))).impElim (.logical (.premise .zero)))))))
def sourceSchema := k.sourceLaw (.var (n := 4) 0) (.var 1) (.var 2) (.var 3)
def sourceApply (h : Slot.formulaPeak k.sourceSchema < S.arity) (x y z v : Term n) :
    Procedure S Δ (k.sourceLaw x y z v) := by
  let σ := Evaluation.args x y z v
  have a : Procedure S Δ (k.sourceSchema.subst σ) := .fixed σ (k.sourceProof _ _ _ _) h
  have ef (b : Bool) : (flag (n := 4) b).subst σ = flag b := by
    cases b <;> simp only [flag,Term.subst_zero,Term.subst_one,↓reduceIte,Bool.false_eq_true]
  simp only [sourceSchema,sourceLaw,Lift.rises,accepts,Formula.subst,Term.subst_ternary,ef,
    Term.subst_one,Term.subst] at a
  exact a
end Kind

def keepLaw (x g y z : Term n) :=
  Formula.imp (.eq (TreeScan.ctx x) g)
    (.imp (.eq (.ternary keepProgram x y z) .one) (keeping x g y))
def keepProof (x g y z : Term n) : Proof [] (keepLaw x g y z) := by
  let Γ := [Formula.eq (.ternary keepProgram x y z) .one,Formula.eq (TreeScan.ctx x) g]
  have p : Proof Γ (.eq (TreeScan.ctx x) g) := .logical (.premise (.succ .zero))
  have a := readKeep (Δ := Γ) (x := x) (y := y) (z := z) (.logical (.premise .zero))
  have e := mapTwo .nodeCode (mapTwo .pairCode (.refl .one)
    (mapTwo .pairCode (.refl (tagTerm 1 (argument x))) p)) (.refl (pair (TreeScan.lhs x) .zero))
  exact .impIntro (.impIntro (.conjIntro (a.conjLeft.eqTrans e)
    (.conjIntro ((mapTwo Lists.included (.refl _) p.symmEq).eqTrans a.conjRight.conjLeft)
      a.conjRight.conjRight)))
def keepSchema := keepLaw (.var (n := 4) 0) (.var 1) (.var 2) (.var 3)
def keepApply (h : Slot.formulaPeak keepSchema < S.arity) (x g y z : Term n) :
    Procedure S Δ (keepLaw x g y z) := by
  let σ := Evaluation.args x g y z
  have a : Procedure S Δ (keepSchema.subst σ) := .fixed σ (keepProof _ _ _ _) h
  simp only [keepSchema,keepLaw,keepSub,TreeScan.ctx,TreeScan.fields,Script.Scan.hd,Formula.subst,
    Term.subst_ternary,Term.subst_unary,Term.subst_one,Term.subst] at a
  exact a

def reject (gt : 3 < S.arity) (small : Slot.formulaPeak keepSchema < S.arity)
    (k : Kind) (q : Program 3) (u : Term n)
    (src : Procedure S Δ (Bridge.source q u))
    (more : Procedure S Δ (remainingThree q u))
    (h : Procedure S Δ (.eq (branchValue k.rule q (registerNode u)) .one)) :
    Procedure S Δ .falsum := by
  have same := src.conjRight.conjLeft
  have off := src.conjLeft
  cases k with
  | clash => exact more.conjRight.conjRight.impElim (join gt same h)
  | split => exact more.conjRight.conjLeft.impElim (join gt same h)
  | inst => exact more.conjLeft.impElim (join gt same h)
  | cut => exact off.conjRight.conjLeft.impElim (join gt same h)
  | unpack => exact off.conjRight.conjRight.conjLeft.impElim (join gt same h)
  | witness => exact off.conjRight.conjRight.conjRight.impElim (join gt same h)
  | keep =>
    let x := registerNode u
    let y := Term.unary (TreeScan.scan q) (TreeScan.lhs x)
    let z := Term.unary (TreeScan.scan q) (TreeScan.rhs x)
    have a := ((keepApply (Δ := Δ) small x (registerContext u) y z).impElim same).impElim h
    have p := enterScan (q := q) (x := TreeScan.lhs x) gt
      a.conjRight.conjRight.conjLeft a.conjRight.conjRight.conjRight
    exact off.conjLeft.impElim (join gt a.conjLeft (join gt a.conjRight.conjLeft p))
end Structural
namespace Structural
open FixedLookup
open FixedLookup.NumberGate.LiteralPass (remainingThree)
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session
open Dynamic.Session.Prune (branch)
open FixedBook (full)
open Slot (registerNode registerContext)
open Inaccessible.Induction.Transfer.Index (legacy)
open Script.Scan (nonzeroTerm)
open TreeScan (ctx argument)
variable {x y z l r a b u g : Term n} {S : Slot 2}
set_option maxHeartbeats 250000

def obligation (b : Bool) (q : Program 3) (l : Term n) :=
  if b then TreeScan.accepted q l else Formula.eq .one .one

def rising (gt : 3 < S.arity) (b : Bool) (q : Program 3)
    (e : Procedure S Δ (.eq x l)) (v : Procedure S Δ (obligation b q l)) :
    Procedure S Δ (Lift.rises (Kind.flag b) (.unary (TreeScan.scan q) x)) := by
  cases b with
  | true =>
    have a : Procedure S Δ (TreeScan.accepted q x) := Procedure.chainEq gt
      (Procedure.unary gt (TreeScan.scan q) e) v
    exact .impElim (.impIntro (.impIntro (.logical (.premise (.succ .zero))))) a
  | false =>
    exact .impIntro (.small gt (.absurd (.impElim ⟨.succNotZero .zero,fun _ _ => trivial⟩
      (ArithmeticRow.symmEq (.logical (.premise .zero))))))

def schema (k : Kind) (q : Program 3) (u x l r : Term n) :=
  Formula.imp (Bridge.source q u) (.imp (remainingThree q u)
    (.imp (k.accepts x) (.imp (.eq (TreeScan.lhs x) l) (.imp (.eq (TreeScan.rhs x) r)
      (.imp (obligation k.needL q l) (.imp (obligation k.needR q r) (Formula.eq (registerNode u) x).neg))))))

def solve (gt : 3 < S.arity) (small : Slot.formulaPeak keepSchema < S.arity)
    (k : Kind) (bound : Slot.formulaPeak k.sourceSchema < S.arity)
    (q : Program 3) (u x l r : Term n) : Procedure S [] (schema k q u x l r) := by
  let v := registerNode u
  let Γ := [Formula.eq v x,obligation k.needR q r,obligation k.needL q l,
    Formula.eq (TreeScan.rhs x) r,Formula.eq (TreeScan.lhs x) l,
    k.accepts x,remainingThree q u,Bridge.source q u]
  have e : Procedure S Γ (.eq v x) := .logical (.premise .zero)
  have b := Procedure.unary gt .rightCode (Procedure.unary gt .pred e)
  have el : Procedure S Γ (.eq (TreeScan.lhs v) l) :=
    Procedure.chainEq gt (Procedure.unary gt .leftCode b)
      (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
  have er : Procedure S Γ (.eq (TreeScan.rhs v) r) :=
    Procedure.chainEq gt (Procedure.unary gt .rightCode b)
      (.logical (.premise (.succ (.succ (.succ .zero)))))
  have left := rising gt k.needL q el (.logical (.premise (.succ (.succ .zero))))
  have right := rising gt k.needR q er (.logical (.premise (.succ .zero)))
  have law := ((k.sourceApply (Δ := Γ) bound x (.unary (TreeScan.scan q) (TreeScan.lhs v))
    (.unary (TreeScan.scan q) (TreeScan.rhs v)) v).impElim e)
  have ans := ((law.impElim left).impElim right).impElim
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
  have j := reject gt small k q u
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))) ans
  exact .impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro (.impIntro j)))))))

def awaken (room : ScanTable.Space S) (p q r : Program 3) (x : Term n) :
    Procedure S [] (.imp (nonzeroTerm x) (.imp (Main.loaded p q r x)
      (TreeScan.accepted (assembled p q r) x))) := by
  let f := assembled p q r
  let Γ := [Main.loaded p q r x,nonzeroTerm x]
  let s := FixedBook.middle (inner p q)
  have gt := room.wide
  have e := openScan (Δ := Γ) room f x (.logical (.premise (.succ .zero)))
  exact .impIntro (.impIntro (Procedure.chainEq gt e (Procedure.chainEq gt
    (.small gt (Dynamic.Session.Prune.branch (legacy s) r f x))
    ((rightAt gt _ _).impElim (.logical (.premise .zero))))))
end Structural
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer