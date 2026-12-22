import TimeTravelZF.CertificateSessionMinimumSeedFallbackOverride
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup.Fallback
open Program Stopping PRLogic PRA Parameter Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic Dynamic.Session Dynamic.Session.MinimumBody
open Opaque (Codes Tail source fuelWidth opened plug)
open AmbientData.FramePack (readSlot)
open TreeScan.Travel.Inputs
open AddressCode (ctxCode)
open Dynamic.Session.PhysicalLaunch.Switch (Same)
open Slot (peak packedCost)
open Pattern (eval)
set_option maxHeartbeats 600000
set_option maxRecDepth 7000
set_option pp.maxSteps 110

variable {S : Slot 2} {d i : Nat} {f : Program d} {x p : Term 2} {u : Program 2}

def guardCode (ok : S.Good []) (e : S.compiled [] (.binary u x p) f) :
    S.compiled [] (.binary (Search.safe d u) x p) f := by
  have live : Proof [] (symbolOk (.numeral d) (.binary u x p)) :=
    (mapTwo Symbol.valid e (.refl _)).eqTrans (Slot.valid ok f)
  exact (Search.safeEq d u x p).eqTrans ((RootCode.yes _ _ live).eqTrans e)

def liftCode (t : Term 1) (p : Term 2) (lt : peak f < S.arity)
    (e : eval (Descend.single i) t = Arithmetic.Certificate.program f) :
    S.compiled [] (.binary (Codes.lift t) (.numeral i) p) f := by
  have same (v : Term 2) : Proof [] (.eq (.binary (Codes.lift t) (.numeral i) v)
      (.unary (Test.term t) (.numeral i))) :=
    unaryComp (Test.term t) (.proj 0) (slots (.numeral i) v) (.equation (.proj 0 _))
  have g := ground (n := 2) (Δ := []) (Codes.lift t) i 0
  rw [show (Codes.lift t).eval (two i 0) = Arithmetic.Certificate.program f from e] at g
  exact ((same p).eqTrans (same .zero).symmEq).eqTrans (g.eqTrans (S.unaffected f lt))

def fixedEntry (t : Term 1) (p : Term 2) (lt : peak f < S.arity)
    (e : eval (Descend.single i) t = Arithmetic.Certificate.program f) (ok : S.Good []) :
    S.compiled [] (.binary (Search.safe d (Search.pull (Codes.seed 33) (Codes.lift t)))
      (.numeral i) p) f :=
  guardCode ok ((Search.pullEq (Codes.seed 33) (Codes.lift t) (.numeral i) p).eqTrans
    (liftCode t _ lt e))

structure Kit (C : Codes) (k : Nat) (L : Aux.Ctx) where
  check : Term 1
  physical : Term 1
  resume : Term 1
  checkEq : C.check = Codes.lift check
  physicalEq : C.physical = Codes.lift physical
  resumeEq : C.resume = Codes.lift resume
  gateEval : ∀ A, eval (Descend.single (formulaCode A)) C.gate =
    Arithmetic.Certificate.program (source (model k) A).gate
  checkEval : ∀ A, eval (Descend.single (formulaCode A)) check =
    Arithmetic.Certificate.program (source (model k) A).check
  physicalEval : ∀ A, eval (Descend.single (formulaCode A)) physical =
    Arithmetic.Certificate.program (source (model k) A).physical
  resumeEval : ∀ A, eval (Descend.single (formulaCode A)) resume =
    Arithmetic.Certificate.program (source (model k) A).resume
  price : ∀ A ∈ L, ∀ p : Term 2, Proof [] (.eq (.binary C.next (.numeral (formulaCode A)) p)
    (.binary (priceProgram k A) (.numeral (formulaCode A)) p))

def heads {b : Setup} {L : Aux.Ctx} (kit : Kit b.C b.k L)
    (h : reserveFor b.k ≤ b.reserve) : b.FixedHeads L := by
  intro F A a
  let xs := Term.numeral (n := 2) (ctxCode L)
  let p := Pack.param b.k b.C F xs
  let S := readSlot 33 b.width p
  let u := Term.numeral (n := 2) (formulaCode A)
  let r := b.priced h A
  have ok : S.Good [] := AmbientData.FramePack.good 33 b.width p
  refine ⟨guardCode ok (liftCode b.C.gate p r.gate (kit.gateEval A)),?_,?_,?_,?_⟩
  · change S.compiled [] (.binary (Search.safe 3 (Search.pull (Codes.seed 33) b.C.check))
      u p) (source b.session A).check
    rw [kit.checkEq]
    exact fixedEntry kit.check p r.check (kit.checkEval A) ok
  · change S.compiled [] (.binary (Search.safe 3 (Search.pull (Codes.seed 33) b.C.physical))
      u p) (source b.session A).physical
    rw [kit.physicalEq]
    exact fixedEntry kit.physical p r.physical (kit.physicalEval A) ok
  · exact guardCode ok ((Search.pullEq (Codes.seed 33) b.C.next u p).eqTrans
      ((mapTwo b.C.next (.refl u) (Pack.seedProof b.k b.C F xs)).eqTrans
      ((kit.price A a _).eqTrans (priceAt b F xs A r.fuel))))
  · change S.compiled [] (.binary (Search.safe 3 (Search.pull (Codes.seed 33) b.C.resume))
      u p) (source b.session A).resume
    rw [kit.resumeEq]
    exact fixedEntry kit.resume p r.resume (kit.resumeEval A) ok

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup.Fallback
