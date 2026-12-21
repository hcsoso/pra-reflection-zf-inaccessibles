import TimeTravelZF.CertificatePathNestedRead

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y a b d i : Term n}

open TreeScan.Travel.Inputs.Archive.Links (compatible sourceF)
open TreeScan.Travel.Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Store (frameOf)
open Pattern (index up)
open Inaccessible.Induction.NumericBridge (quoted)

open TreeScan.Travel (fst snd)
open Target (unaryEq binaryEq)


open TreeScan.Travel.Agreement hiding project
open Walk (Action)
variable {t z : Term n}

open Template (Row Ambient pairMove)
open Template.Standard (Admissible)
variable {σ : Pattern.Slots n 2}

open Recover (ref)
open TreeScan (incBound withinFromSub extendBound)

open Fusion (admissible lifted)
open Script.Scan (nonzeroTerm liveEq)

variable {g : Term n}

def splitEnvironment (h : Proof Δ (envOk w (cons a g))) :
    Proof Δ (.conj (well w a) (envOk w g)) := by
  let xs := env Context.step (cons a g) w
  let test := gate (Sentence.valid.apply₂ (lhs X) W) (constNat 2 1) (fetch (rhs X) W)
  have i := sourceAt (Δ := Δ) Context.step (cons a g) w
  have d := depthAt (Δ := Δ) Context.step (cons a g) w
  have e := (unfoldAt (Δ := Δ) Context.step (cons a g) w).eqTrans
    (takeSucc X (constNat 2 1) test xs (i.eqTrans (nodeEq _ _)) (.refl _))
  have l := binaryComp Sentence.valid _ _ xs (MP.left i) d
  have b := gateElim l (constantAt 1 xs) (e.symmEq.eqTrans h)
  have old := prior (MP.right i) d (WidthScan.less w (rightBound a g))
  exact .conjIntro b.conjLeft (old.symmEq.eqTrans b.conjRight)

def shifted (g w : Term n) := Formula.imp (envOk w g) (envOk (.unary .succ w) (outerCtx g))

def shiftedNil (w : Term n) : Proof Δ (shifted .zero w) :=
  .impIntro ((mapTwo Context.valid Template.emptyShift (.refl _)).eqTrans (nilEnv _))

def shiftedCons (a g w : Term n) (ih : Proof Δ (shifted g w)) :
    Proof Δ (shifted (cons a g) w) := by
  let H := envOk w (cons a g)
  have q := splitEnvironment (Δ := H :: Δ) (w := w) (a := a) (g := g) (.logical (.premise .zero))
  have ctx := (PRA.under H ih).impElim q.conjRight
  exact .impIntro ((mapTwo Context.valid (Template.extendShift _ _) (.refl _)).eqTrans
    (extendEnv (Lifting.weaken q.conjLeft) ctx))

theorem shiftSpecialized (g w : Term n) :
    (shifted (n := 2) (.var 0) (.var 1)).subst (Scan.slots g w) = shifted g w := by
  simp only [shifted,envOk,outerCtx,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.subst_one,Term.subst,Scan.slots,Fin.cases_zero]
  rfl

def shiftEnv (h : Proof Δ (envOk w g)) :
    Proof Δ (envOk (.unary .succ w) (outerCtx g)) :=
  (AnswerCode.Route.Plan.inductionOn shifted (.imp (.eq _ _) (.eq _ _)) shiftSpecialized
    shiftedNil shiftedCons g w).impElim h

def repeatEnv (h : Proof Δ (envOk w g)) (m : Nat) :
    Proof Δ (envOk (Pattern.width w m) (Nat.repeat outerCtx m g)) := by
  match m with
  | 0 => exact h
  | m+1 => exact shiftEnv (repeatEnv h m)

def fromEnv (h : Proof Δ (envOk w g)) : Ambient Δ w where
  tail m := Nat.repeat outerCtx m g
  valid := repeatEnv h
  shift _ := .refl _

end TimeTravelZF.Arithmetic.Certificate.ClaimCode.Path