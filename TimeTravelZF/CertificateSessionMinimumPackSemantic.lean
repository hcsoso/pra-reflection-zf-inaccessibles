import TimeTravelZF.CertificateSessionMinimumPackFrame
import TimeTravelZF.CertificateSessionMinimumStandard
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic.Session.MinimumBody.Opaque (Codes)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open PathFold.Packed.Vector (pack programFor)
open Uniform.Fields (ordinaryCode)
open Uniform.Fields.Searches (Installed data)
open ScannerCode (fixedP)
open Pattern (Slots)
variable {m n : Nat} {Δ : List (Formula 2)} {xs : Term 2}
set_option maxHeartbeats 350000
set_option maxRecDepth 5000



open AmbientData.FramePack (inputs)


open Pattern (eval)
open Pattern.Standard (closed)
open Stopping (two)
open AmbientData.FramePack (field readSlot)
private def p : Term 2 := .var 1

def project (v : Fin n → Program 2) (i : Fin n) :
    Proof [] (.eq (.unary (programFor (.var i)) (.binary (bundle v) xs input))
      (.binary (v i) xs input)) := by
  let τ := fun j => Term.binary (v j) xs input
  have eq : Represents [] xs (bundle v) (pack τ) := bundleEq (fun _ => .refl _)
  exact (mapOne _ eq).eqTrans (PathFold.Packed.Vector.recover (.var i) τ)

variable (k : Nat) (C : Codes) (F : Data m) (xs : Term 2)

def param := Term.binary (program k C F) xs input

def extract (i : Fin 13) :
    Proof [] (.eq (field m i (param k C F xs)) (.binary (symbols k C F i) xs input)) := by
  have get : Proof [] (.eq (.unary (AmbientData.payload m) (param k C F xs))
      (.binary (bundle (symbols k C F)) xs input)) := project (frame k C F) 2
  exact (mapOne (programFor (.var i)) get).eqTrans (project (symbols k C F) i)

def seedProof :
    Proof [] (.eq (.unary (Codes.seed m) (param k C F xs)) (fuel k)) :=
  (unaryComp (programFor (.var (n := 13) 0)) (AmbientData.payload m)
    (Fin.cases (param k C F xs) Fin.elim0) (.refl _)).eqTrans
    ((extract k C F xs 0).eqTrans (guardEq (readEq _)))

def priceProof : Proof [] (.eq (field m 4 (param k C F xs)) (Layout.symbol k)) :=
  (extract k C F xs 4).eqTrans (readEq _)

theorem seedEval (ρ : Fin 2 → Nat) :
    (Codes.seed m).eval (Descend.single (eval ρ (param k C F xs))) = eval ρ (fuel k) :=
  closed (seedProof k C F xs) ρ

theorem priceEval (ρ : Fin 2 → Nat) (d a : Nat) :
    eval (two a (eval ρ (param k C F xs))) ((readSlot m d p).code (Slot.unaryMark (.zero d))) =
      eval ρ (fuel k) := by
  let S := readSlot m d p
  rw [show (readSlot m d p).code (Slot.unaryMark (.zero d)) = RootCode.gate (field m 4 p)
    from Slot.markCode S (.zero S.arity)]
  have e := priceProof k C F xs
  have eq : Proof [] (.eq (RootCode.gate (field m 4 (param k C F xs))) (fuel k)) :=
    mapThree RootCode.guardP (mapTwo Symbol.valid e (.refl _)) e (.refl _)
  exact closed eq ρ

theorem priceValid (k : Nat) (ρ : Fin 2 → Nat) :
    ∃ f : Program 1, eval ρ (fuel k) = Arithmetic.Certificate.program f :=
  by
    have h : eval ρ (.binary Symbol.valid (fuel k) .one) = eval ρ .one :=
      closed (RootCode.gateOk (Layout.symbol k)) ρ
    rw [TupleCode.binaryEval,show eval ρ .one = 1 from rfl] at h
    exact (Symbol.validIff _ 1).mp h

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack
