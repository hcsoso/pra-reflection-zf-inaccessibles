import TimeTravelZF.CertificateSessionMinimumPack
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

structure Data (m : Nat) where
  width : Program 2
  context : Program 2
  argument : Fin m → Program 2
  scan : Program 2
  extra : Fin 4 → Program 2

variable (k : Nat) (C : Codes) (F : Data m)

def fuel := RootCode.gate (Layout.symbol k)
def price := read (Layout.symbol k)
def symbol (f : Program 2) := f.apply₂ (.proj 0) (guarded (price k))
def inner := symbol k C.gateSearch.machine
def raw := legacy k (guarded (inner k C))
def ordinary := service k (raw k C)
def admission := select (guarded (ordinary k C)) (read (Admission.extra Admission.bounded))

def port (f : Program 2) := join (RootCode.guardThree (.var 0)) f f

def symbolEq (f : Program 2) : Represents Δ xs (symbol k f) (.binary f xs (fuel k)) :=
  binaryComp f _ _ (slots xs input) (.equation (.proj 0 _)) (guardEq (readEq _))

def portEq (f : Program 2) :
    Represents Δ xs (port (symbol k f)) (RootCode.guardThree (.binary f xs (fuel k))) := by
  have e := joinEq (RootCode.guardThree (.var 0)) (symbolEq (Δ := Δ) (xs := xs) k f) (symbolEq k f)
  simp only [RootCode.guardThree,RootCode.guardTerm,Term.subst_ternary,Term.subst_binary,
    numberSubst,Term.subst] at e
  exact e

def symbols : Fin 13 → Program 2 := fun i => match i.val with
  | 0 => guarded (price k)
  | 1 => F.scan
  | 2 => port (symbol k C.nextSearch.machine)
  | 3 => port (symbol k C.resumeSearch.machine)
  | 4 => price k
  | 5 => admission k C
  | 6 => ordinary k C
  | 7 => raw k C
  | 8 => inner k C
  | 9 => F.extra 0
  | 10 => F.extra 1
  | 11 => F.extra 2
  | _ => F.extra 3

def frame : Fin (m+3) → Program 2 :=
  Fin.cases F.width (Fin.cases F.context (Fin.cases (bundle (symbols k C F)) F.argument))

def program := bundle (frame k C F)

variable {k C F} {P : Slot.Ports} {z : Uniform.Fields} {w g : Term 2} {σ : Slots 2 m}

structure Provides (Δ : List (Formula 2)) (xs : Term 2) (F : Data m)
    (P : Slot.Ports) (w g : Term 2) (σ : Slots 2 m) where
  width : Represents Δ xs F.width w
  context : Represents Δ xs F.context g
  argument : ∀ i, Represents Δ xs (F.argument i) (σ 0 i)
  scan : Represents Δ xs F.scan P.scan
  extra : ∀ i, Represents Δ xs (F.extra i) (P.unary (i.val+2))

def symbolsEq (h : Installed k P (data C xs (fuel k))) (test : z.test = ordinaryCode k P)
    (scan : Represents Δ xs F.scan P.scan)
    (extra : ∀ i, Represents Δ xs (F.extra i) (P.unary (i.val+2))) :
    ∀ i, Represents Δ xs (symbols k C F i)
      (AmbientData.FramePack.vector (z.frame k P) (fuel k) i) := by
  have r : Represents Δ xs (raw k C) (P.unary 0) := by
    rw [h.gate]
    exact legacyEq k (guardEq (symbolEq k C.gateSearch.machine))
  have o : Represents Δ xs (ordinary k C) z.test := by
    rw [test]
    exact serviceEq k P r
  intro i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
    (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun i => Fin.elim0 i))))))))))))) i
  · exact guardEq (readEq _)
  · exact scan
  · change Represents Δ xs _ P.ticket
    rw [h.ticket]
    exact portEq _ _
  · change Represents Δ xs _ P.reply
    rw [h.reply]
    exact portEq _ _
  · exact readEq _
  · exact selectEq (guardEq o) (readEq _)
  · exact o
  · exact r
  · change Represents Δ xs _ (P.unary 1)
    rw [h.inner]
    exact symbolEq _ _
  · exact extra 0
  · exact extra 1
  · exact extra 2
  · exact extra 3

def equation (h : Installed k P (data C xs (fuel k))) (test : z.test = ordinaryCode k P)
    (v : Provides Δ xs F P w g σ) :
    Proof Δ (.eq (.binary (program k C F) xs input) (AmbientData.FramePack.inputs w g (fuel k) σ (z.frame k P))) := by
  apply bundleEq
  intro i
  exact Fin.cases v.width (Fin.cases v.context
    (Fin.cases (bundleEq (symbolsEq (F := F) h test v.scan v.extra)) v.argument)) i

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack
