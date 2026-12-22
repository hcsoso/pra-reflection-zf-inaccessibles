import TimeTravelZF.CertificateSessionMinimumSeedFallback
import TimeTravelZF.CertificateSessionMinimumSeedSwitchSame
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

variable {S T : Slot 2} {Γ : List (Formula 2)} {D E : Session}

def sameOne {m : Nat} {f g : Program 1} {x y : Program m}
    (gt : 3 < min S.arity T.arity) (e : Same S T Γ f g) (a : Same S T Γ x y) :
    Same S T Γ (f.apply₁ x) (g.apply₁ y) :=
  Same.via (.one (by omega) (Same.first S f) (Same.first S x))
    (.one (by omega) e.eq a.eq)

def sameNext (A : Aux.F) (h : fuelWidth D.k ≤ min S.arity T.arity) (k : D.k = E.k)
    (eq : Same S T Γ D.fuel E.fuel) :
    Same S T Γ (source D A).next (source E A).next := by
  have bound := Nat.lt_of_succ_le h
  have low := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) bound
  have left := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) bound
  rw [Opaque.openCost D.k (.roof 0) A] at low
  have gt : 3 < min S.arity T.arity :=
    Nat.lt_trans (by decide : 3 < 12) (Nat.lt_of_le_of_lt (Nat.le_max_left ..) low)
  have pay := sameOne gt eq (Same.fixed Program.leftCode left)
  have parts : ∀ j, Same S T Γ (Test.term (plug D.fuel j)) (Test.term (plug E.fuel j)) := by
    intro j
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))) j
    · exact Same.fixed (.proj (0 : Fin 2)) (Nat.lt_trans (by decide) gt)
    · exact Same.fixed (.proj (1 : Fin 2)) (Nat.lt_trans (by decide) gt)
    · exact sameOne gt pay (Same.fixed (.proj (0 : Fin 2)) (Nat.lt_trans (by decide) gt))
  have u := Same.under (Opaque.opened D.k A) (Nat.lt_of_le_of_lt (Nat.le_max_right ..) low) parts
  rw [Opaque.plugEq D A] at u
  rw [k,Opaque.plugEq E A] at u
  change Same S T Γ (Legacy.liftTest (Test.term (MinimumBody.next D A (.var 0) (.var 1))))
    (Legacy.liftTest (Test.term (MinimumBody.next E A (.var 0) (.var 1))))
  exact Same.two gt u (Same.fixed (.proj (0 : Fin 3)) (Nat.lt_trans (by decide) gt))
    (Same.fixed (.proj (1 : Fin 3)) (Nat.lt_trans (by decide) gt))

def model (k : Nat) : Session :=
  ⟨k,.zero 1,.zero 1,.zero 1,.zero 1,.zero 3,.zero 3,.zero 3,.zero 2⟩

def testFrame (k : Nat) : Slot 2 := ⟨fuelWidth k, fun _ => .zero, fun _ => .var 1⟩
def testSession (k : Nat) := {model k with fuel := Slot.unaryMark (.zero (fuelWidth k))}

def priceProgram (k : Nat) (A : Aux.F) :=
  Test.term ((testFrame k).code (source (testSession k) A).next)

theorem priceEval (k : Nat) (A : Aux.F) (f : Program 1) :
    (priceProgram k A).eval (two (formulaCode A) (Arithmetic.Certificate.program f)) =
      Arithmetic.Certificate.program (source {model k with fuel := f} A).next := by
  let ρ := two (formulaCode A) (Arithmetic.Certificate.program f)
  have h : eval ρ ((testFrame k).code (testSession k).fuel) = Arithmetic.Certificate.program f := by
    rw [show (testFrame k).code (testSession k).fuel = RootCode.gate (.var 1)
      from Slot.markCode (testFrame k) (.zero (testFrame k).arity)]
    exact RootCode.gateEval ρ (f := f) rfl
  exact Opaque.fuelRender (testSession k) (testFrame k) ρ A f (Nat.le_refl _) h

def applySlot (S : Slot 2) (p : Program 3) (x y : Term 2) :
    Proof (n := 2) [] (.eq (.binary (Test.term (S.code p)) x y)
      ((PathFold.Packed.Rename.slot (slots x y) S).code p)) := by
  rw [← PathFold.Packed.Rename.subCode]
  exact Test.termEq (slots x y) _

set_option maxHeartbeats 300000 in
def priceAt (b : Setup) (F : Pack.Data 33) (x : Term 2) (A : Aux.F)
    (h : fuelWidth b.k ≤ b.width) :
    let p := Pack.param b.k b.C F x
    let S := readSlot 33 b.width p
    S.compiled [] (.binary (priceProgram b.k A) (.numeral (formulaCode A)) (fuel b.k))
      (source b.session A).next := by
  let p := Pack.param b.k b.C F x
  let S := readSlot 33 b.width p
  let σ := slots (.numeral (formulaCode A)) (fuel b.k)
  let U := PathFold.Packed.Rename.slot σ (testFrame b.k)
  have e : Proof [] (.eq (.binary (priceProgram b.k A) (.numeral (formulaCode A)) (fuel b.k))
      (U.code (source (testSession b.k) A).next)) :=
    applySlot (testFrame b.k) (source (testSession b.k) A).next _ _
  have mark : Same U S [] (testSession b.k).fuel b.session.fuel := by
    have lhs : U.code (testSession b.k).fuel = RootCode.gate (fuel b.k) :=
      Slot.markCode U (.zero U.arity)
    have rhs : S.code b.session.fuel = RootCode.gate (AmbientData.FramePack.field 33 4 p) :=
      Slot.markCode S (.zero S.arity)
    have pay := Pack.priceProof b.k b.C F x
    have h : Proof [] (.eq (RootCode.gate (fuel b.k))
        (RootCode.gate (AmbientData.FramePack.field 33 4 p))) :=
      (RootCode.yes _ _ (RootCode.gateOk (Layout.symbol b.k))).eqTrans
        (mapThree RootCode.guardP (mapTwo Symbol.valid pay (.refl _)) pay (.refl _)).symmEq
    exact (congrArg (fun t => Proof [] t) (congr (congrArg Formula.eq lhs) rhs)).mpr h
  have next := (sameNext (S := U) (T := S) (Γ := []) (D := testSession b.k) (E := b.session) A
    (Nat.le_min.mpr ⟨Nat.le_refl _,h⟩) rfl mark).eq
  exact e.eqTrans next

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup.Fallback
