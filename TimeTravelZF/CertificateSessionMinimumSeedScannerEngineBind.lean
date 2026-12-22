import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineCut
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open ClaimCode.Path.ArithmeticRead (direct directValid)
open TreeScan.Travel.Agreement
open Script.Scan (nonzeroTerm liveEq)
open Template (Row pairMove)
open Transfer Aux Aux.Replay
open Safe
open ScannerCode (fixedP)
open RootCut (four)
set_option maxRecDepth 9000
set_option maxHeartbeats 90000
set_option pp.maxSteps 120
namespace Layers
variable {Γ : List (Formula 2)} {W G X Y Z U A B C : Term 2}

open TreeScan Lowering
variable {n : Nat} {v : Fin n → Term 2}
variable (ctx : Proof Γ (envOk W G)) (u : Proof Γ (symbolOk (.numeral 3) U))
variable (valid : ∀ i, Proof Γ (expression W (v i)))

open Literal (rep)
open Script.Counter (block)

def principal (a b g : Term n) := present g (rendered (block a b))

theorem submit (v : Fin n → Term 2) (a b g r : Term n) :
    let σ := four (Pattern.expr v a) (Pattern.expr v b) (Pattern.expr v g) (Pattern.expr v r)
    Unary.needAt σ = Pattern.form (direct v) (present g
      (tagTerm 10 (joinCode 9 (rendered a) (rendered b)))) := by
  intro σ
  rw [Unary.needEq]
  let l := Term.binary .contextMember (.var (n := 4) 2)
    (tagTerm 10 (joinCode 9 (rendered (.var 0)) (rendered (.var 1))))
  change equals (Pattern.expr σ l) (Pattern.expr σ .one) = _
  unfold σ
  rw [onFour,onFour,Term.subst_one]
  simp only [l,rendered,tagTerm,joinCode,Term.subst_binary,Term.subst_unary,Pattern.substNum]
  rfl

include ctx u valid in
def blockAt (a b g r : Term n)
    (pos : Row Γ W G (Pattern.form (direct v) (principal a b g)))
    (child : Row Γ W G (readAt U v r (Tuple.context (rendered a) (rendered b) g))) :
    Row Γ W G (readAt U v (Tuple.openCell (rendered a) (rendered b) g r) g) := by
  let σ := four (Pattern.expr v a) (Pattern.expr v b) (Pattern.expr v g) (Pattern.expr v r)
  let τ := four a b g r
  let Q := present g (tagTerm 10 (joinCode 9 (rendered a) (rendered b)))
  have law : Proof [] (.imp (principal a b g) Q) :=
    .impIntro (Literal.member (Tuple.renderBlock _ _) (.logical (.premise .zero)))
  let v₀ := directValid valid
  let t := Template.Standard.applyFixed v₀ (ClaimCode.Path.fromEnv ctx) law
  let w := Pattern.formProof v₀.valid Q
  let p : Row Γ W G (Pattern.form (direct v) Q) := ⟨_,applyRow ctx w t.check pos.check⟩
  let need := (congrArg (Row Γ W G) (submit v a b g r)).mpr p
  let mid := Tuple.context (rendered (.var (n := 4) 0)) (rendered (.var 1)) (.var 2)
  let top := Tuple.openCell (rendered (.var (n := 4) 0)) (rendered (.var 1)) (.var 2) (.var 3)
  have ei : mid.subst τ = Tuple.context (rendered a) (rendered b) g := by
    simp only [mid,Tuple.context,push,tagTerm,joinCode,rendered,imageOf,Term.subst_binary,
      Term.subst_unary,Pattern.substNum]
    rfl
  have eo : top.subst τ = Tuple.openCell (rendered a) (rendered b) g r := by
    rw [show top = Tuple.openCell _ _ _ _ from rfl,TupleCode.openSub]
    simp only [rendered,Term.subst_unary]
    rfl
  have c : Row Γ W G (reads (ScannerCode.scanner U) (σ 3) (Pattern.expr σ mid)) := by
    unfold σ
    rw [onFour,ei]
    exact child
  have ok := fourOk (Pattern.exprProof v valid a) (Pattern.exprProof v valid b)
    (Pattern.exprProof v valid g) (Pattern.exprProof v valid r)
  let out := Unary.openedAt ctx u ok need c
  rw [onFour,eo] at out
  exact out

def localAt (i b g : Term n) := Tuple.localCtx i b g
def extra (i b g : Term n) := deniedCtx (rep i 0) (localAt i b g)

def use (i b g : Term n) :
    Proof [] (provesAt Rise.emptyScanner (Reader.useTree i (extra i b g)) (extra i b g)) :=
  (Reader.useNumeral (.zero 3) (d := .one) (withinSelf _) (presentTail _ (presentHead _ _))
    (presentHead _ _)).conjLeft

include ctx u valid in
def bindAt (i b g r : Term n)
    (pos : Row Γ W G (Pattern.form (direct v) (principal (Tuple.actual i) b g)))
    (child : Row Γ W G (readAt U v r (Tuple.extendCtx i b g))) :
    Row Γ W G (readAt U v (Tuple.bind i b g r) g) := by
  let t := localAt i b g
  let y := Reader.useTree i (extra i b g)
  let useRow := fixed ctx u valid y (extra i b g) (use i b g)
  let arg := cut ctx u valid (rep i 0) t r y child useRow
  let move := change ctx u valid _ _ t (Reader.run i t r) arg
  exact blockAt ctx u valid (Tuple.actual i) b g _ pos move

def bindWidth (i b g r d : Term n) :
    Proof [] (.imp (WidthScan.valid r (.unary .succ d)) (WidthScan.valid (Tuple.bind i b g r) d)) := by
  have h : Proof [] (Internal.lower (.unary .succ d) .one) := incBound (fitOfGap (zeroAdd d))
  have y := Reader.useNumeral (Δ := []) (.zero 3) (i := i) (g := extra i b g)
    h (presentTail _ (presentHead _ _)) (presentHead _ _)
  let e := Reader.run (Δ := []) i (localAt i b g) r
  exact .impIntro (WidthScan.witness (WidthScan.unpack
    (WidthScan.change (PRA.under _ e.symmEq) (.refl _)
      (WidthScan.cut (PRA.under _ (Reader.repFit i h)) (.logical (.premise .zero)) (PRA.under _ y.conjRight)))))

end Layers
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
