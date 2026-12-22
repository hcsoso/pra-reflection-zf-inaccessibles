import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineDenialLaw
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

namespace NumericOnly
open TreeScan Lowering
open TreeScan.Travel (fst snd)
open TreeScan.Travel.Inputs
open ObjectWalk (check world)
open ObjectWalk.DiagonalRead (ones accepts)
open SeedDenotation (translated tag arithmetic)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Quoted (numberBody)
variable {n m : Nat} {Δ : List (Formula n)} {w g a b c i d t p x y j r s : Term n}

structure Scope (Δ : List (Formula n)) (w g r d : Term n) where
  env : Proof Δ (envOk w g)
  room : Proof Δ (expression w r)
  width : Proof Δ (expression w d)

def fourOk (h : Scope Δ w g r d) (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b)) :
    ∀ i, Proof Δ (expression w (four r d a b i)) :=
  Fin.cases h.room (Fin.cases h.width (Fin.cases ha (Fin.cases hb (fun j => Fin.elim0 j))))

def unary (h : Scope Δ w g r d) (ha : Proof Δ (expression w a)) (k : Nat)
    (rule : Proof (n := 4) [] (.imp (testAt (.var 0) (.var 1) (.var 2))
      (testAt (.var 0) (.var 1) (tagTerm k (.var 2)))))
    (e : Proof Δ (.eq x (tag k a))) (p : Row Δ w g (value r d a)) : Row Δ w g (value r d x) := by
  let v := four r d a a
  have z := (congrArg (Row Δ w g) (composed v (.var 0) (.var 1) (tagTerm k (.var 2)))).mpr
    (Links.via h.env (fourOk h ha ha)
      (Template.Standard.applyFixed (directValid (fourOk h ha ha)) (ClaimCode.Path.fromEnv h.env) rule) p)
  exact z.cast (move (e.eqTrans (tagEq k v (.var 2))).symmEq (.refl _) (.refl _))

def atomRow (h : Scope Δ w g r d) (ha : Proof Δ (expression w a)) (k : Nat) (hk : k = 6 ∨ k = 7)
    (e : Proof Δ (.eq x (tag k a))) : Row Δ w g (value r d x) := by
  let v := four r d a a
  have z := (congrArg (Row Δ w g) (composed v (.var 0) (.var 1) (tagTerm k (.var 2)))).mpr
    (Template.Standard.applyFixed (directValid (fourOk h ha ha)) (ClaimCode.Path.fromEnv h.env)
      (atom k hk _ _ _))
  exact z.cast (move (e.eqTrans (tagEq k v (.var 2))).symmEq (.refl _) (.refl _))

def bothRow (h : Scope Δ w g r d) (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b))
    (e : Proof Δ (.eq x (tag 9 (SeedDenotation.pair a b)))) (p : Row Δ w g (value r d a))
    (q : Row Δ w g (value r d b)) : Row Δ w g (value r d x) := by
  let v := four r d a b
  have rule : Proof (n := 4) [] (.imp (testAt (.var 0) (.var 1) (.var 2))
      (.imp (testAt (.var 0) (.var 1) (.var 3)) (testAt (.var 0) (.var 1) (joinCode 9 (.var 2) (.var 3))))) :=
    .impIntro (.impIntro (both (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))
  let z := (congrArg (Row Δ w g) (composed v (.var 0) (.var 1) (joinCode 9 (.var 2) (.var 3)))).mpr
    (Links.liftTwo h.env (fourOk h ha hb) rule
      ((congrArg (Row Δ w g) (composed v (.var 0) (.var 1) (.var 2))).mp p)
      ((congrArg (Row Δ w g) (composed v (.var 0) (.var 1) (.var 3))).mp q))
  exact z.cast (move (e.eqTrans (tagEq 9 v (.binary .pairCode (.var 2) (.var 3)))).symmEq (.refl _) (.refl _))

def lifted (h : Scope Δ w g r d) (p : Row Δ w g (value r d r)) :
    Quote.Link Δ w g (Links.Inherit.lift r) r := by
  let v := four r d r r
  have law : Proof (n := 4) [] (.imp (testAt (.var 0) (.var 1) (.var 0))
      (.eq (.unary Commute.targetLift (.var 0)) (.var 0))) :=
    .impIntro (stable (.logical (.premise .zero)))
  have ok := fourOk h h.room h.room
  exact ⟨Quote.callOk _ (fun _ => h.room),h.room,Links.via h.env ok
    (Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv h.env) law)
    ((congrArg (Row Δ w g) (composed v (.var 0) (.var 1) (.var 0))).mp p)⟩

def wide (h : Scope Δ w g r d) (p : Row Δ w g (value r d r)) :
    Row Δ w g (Links.fits r d) := by
  let v := four r d r r
  have law : Proof (n := 4) [] (.imp (testAt (.var 0) (.var 1) (.var 0))
      (accepts (.var 1) (.var 0))) := .impIntro (fits (.logical (.premise .zero)))
  have ok := fourOk h h.room h.room
  exact (congrArg (Row Δ w g) (Links.fitsEq v (.var 0) (.var 1))).mpr (Links.via h.env ok
    (Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv h.env) law)
    ((congrArg (Row Δ w g) (composed v (.var 0) (.var 1) (.var 0))).mp p))

end NumericOnly
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
