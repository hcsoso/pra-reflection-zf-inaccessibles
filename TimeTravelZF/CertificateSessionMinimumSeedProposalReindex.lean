import TimeTravelZF.CertificateSessionMinimumSeedProposalStrip
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup.Suffix
open Program PRLogic PRA Scan
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel (Law cat catNil catCons)
open Script.Scan (passLive)
variable {n : Nat} {Δ : List (Formula n)} {x g y : Term n}
set_option maxHeartbeats 210000
set_option maxRecDepth 7200

open Uniform (hypotheses)
open Inaccessible.Induction.Transfer (Index.bodies)
open AddressCode (ctxCode)
open ContextCode (Batch)

def termCongr {m : Nat} {ρ τ : Fin m → Term n} (h : ∀ j, Proof Δ (.eq (ρ j) (τ j)))
    (a : Term m) : Proof Δ (.eq (a.subst ρ) (a.subst τ)) := by
  match a with
  | .var i => exact h i
  | .app f xs => exact Proof.replaceArgs (.refl _) (fun i => termCongr h (xs i))

def tailCode : Term 2 := .numeral (ctxCode Index.bodies)
def full (xs : Term 2) := catalogue xs Index.bodies
def raw (ys : Term 2) := strip ys tailCode
def recovered (xs : Term 2) : Proof hypotheses (.eq (raw (full xs)) xs) := recover _ _

variable {f g : Term 2 → Term 2}
theorem fullExpr : Expressible full := Expressible.binary Lists.append
  Expressible.variableArg (Expressible.const tailCode)
theorem rawExpr : Expressible raw := Expressible.binary (paramCourse step)
  Expressible.variableArg (Expressible.const tailCode)

theorem compose (a : Expressible f) (b : Expressible g) :
    Expressible (fun x => f (g x)) := by
  obtain ⟨p,ep⟩ := a
  obtain ⟨q,eq⟩ := b
  let τ := Search.triple (.var (n := 3) 0) (.var 1) q
  refine ⟨p.subst τ, fun x => ?_⟩
  rw [Specialize.termComp]
  have h : (fun i => (τ i).subst (bind x)) = bind (g x) := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases (eq x) (fun j => Fin.elim0 j))) i
  rw [h, ep]

def transport (p : Term 3) (ef : ∀ xs, p.subst (bind xs) = f xs) (xs : Term 2) :
    Proof hypotheses (.eq (f (raw (full xs))) (f xs)) := by
  rw [← ef,← ef]
  apply termCongr
  intro i
  exact Fin.cases (.refl _) (Fin.cases (.refl _) (Fin.cases (recovered xs)
    (fun j => Fin.elim0 j))) i

variable {w : Term 2} {L : HistoryInduction.Language}
structure Compiled (L : HistoryInduction.Language) (w : Term 2) (G A : Term 2 → Term 2) where
  code : Term 2 → Term 2
  expr : Expressible code
  valid : ∀ xs, Proof hypotheses ((Certificate.rules L).ok (code (full xs)) w (G (full xs)) (A (full xs)))

theorem compile (r : Batch L w (fun xs => f (full xs)) (fun xs => g (full xs))) :
    Nonempty (Compiled L w f g) := by
  obtain ⟨p,ep⟩ := r.expr
  refine ⟨⟨fun ys => r.code (raw ys), compose r.expr rawExpr, fun xs => ?_⟩⟩
  exact (mapOne (course (Scan.step (Certificate.rules L).scanner)) (transport p ep xs)).eqTrans (r.check xs)

end TimeTravelZF.Arithmetic.Certificate.MinimumFold.Pack.Physical.Setup.Suffix
