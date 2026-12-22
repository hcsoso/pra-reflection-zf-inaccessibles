import TimeTravelZF.CertificateSessionMinimumPackFrame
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


structure OpenData (m : Nat) where
  width : Term 3
  context : Term 3
  argument : Fin m → Term 3
  scan : Term 3
  extra : Fin 4 → Term 3

def bind (xs : Term 2) := Search.triple (.var 0) (.var 1) xs

def compile (u : Term 3) : Program 2 :=
  (Test.term u).apply₃ (read (.var 0)) (read (.var 1)) (.proj 0)

def compileEq (u : Term 3) : Represents Δ xs (compile u) (u.subst (bind xs)) :=
  (ternaryComp (Test.term u) _ _ _ (slots xs input)
    (readEq (.var 0)) (readEq (.var 1)) (.equation (.proj 0 _))).eqTrans
    (Test.termEq (bind xs) u)

def OpenData.build (G : OpenData m) : Data m :=
  ⟨compile G.width,compile G.context,fun i => compile (G.argument i),compile G.scan,fun i => compile (G.extra i)⟩

variable {G : OpenData m} {w g : Term 2} {P : Slot.Ports} {σ : Slots 2 m}

structure Instantiates (G : OpenData m) (xs : Term 2) (P : Slot.Ports)
    (w g : Term 2) (σ : Slots 2 m) : Prop where
  width : G.width.subst (bind xs) = w
  context : G.context.subst (bind xs) = g
  argument : ∀ i, (G.argument i).subst (bind xs) = σ 0 i
  scan : G.scan.subst (bind xs) = P.scan
  extra : ∀ i, (G.extra i).subst (bind xs) = P.unary (i.val+2)

def Instantiates.provides (h : Instantiates G xs P w g σ) :
    Provides Δ xs G.build P w g σ where
  width := by rw [← h.width]; exact compileEq _
  context := by rw [← h.context]; exact compileEq _
  argument i := by rw [← h.argument i]; exact compileEq _
  extra i := by rw [← h.extra i]; exact compileEq _
  scan := by rw [← h.scan]; exact compileEq _

def lift (u : Term 2) := u.subst (Fin.cases (.var (n := 3) 0) (Fin.cases (.var 1) Fin.elim0))

theorem liftEq (u xs : Term 2) : (lift u).subst (bind xs) = u := by
  unfold lift
  rw [PRA.Specialize.termComp]
  have h : (fun i => ((Fin.cases (.var (n := 3) 0) (Fin.cases (.var 1) Fin.elim0) :
      Fin 2 → Term 3) i).subst (bind xs)) = Term.var := by
    funext i
    refine Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)) i <;> rfl
  rw [h,idSub]

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack
