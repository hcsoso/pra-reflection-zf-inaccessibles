import TimeTravelZF.CertificateParameterLimit

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
open Program Stopping Coding PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Inputs
open Pattern (Slots)
open PathCode (binary unary)
open ScannerCode (fixedP)
variable {n m j : Nat} {Δ : List (Formula n)} {slot : Slot n}
variable {x y z b : Term n} {f g h p : Program m}
set_option maxHeartbeats 4000000

def compiled (slot : Slot n) (Δ : List (Formula n)) (x : Term n) (p : Program m) :=
  Proof Δ (.eq x (slot.code p))

namespace compiled

def fixed (p : Program m) (small : peak p < slot.arity) :
    compiled slot Δ (fixedP p) p := slot.unaffected p small

def compose {q : Program j} {v : Arguments m j} (lt : j < slot.arity)
    (a : compiled slot Δ b q) (r : Proof Δ (.eq x (slot.many v))) :
    compiled slot Δ (Fuel.compose (.numeral j) b x) (.comp q v) := by
  unfold compiled
  rw [code,ite_eq_right (show ¬slot.marked m j from fun h => (Nat.ne_of_lt lt) h.2)]
  exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode a r))

def one (gt : 3 < slot.arity) {q : Program 1}
    (a : compiled slot Δ b q) (r : compiled slot Δ x f) :
    compiled slot Δ (unary b x) (q.apply₁ f) :=
  compose (v := .cons f .nil) (by omega) a (mapTwo .nodeCode r (.refl _))

def two (gt : 3 < slot.arity) {q : Program 2}
    (a : compiled slot Δ b q) (r : compiled slot Δ x f) (s : compiled slot Δ y g) :
    compiled slot Δ (binary b x y) (q.apply₂ f g) :=
  compose (v := .cons f (.cons g .nil)) (by omega) a
    (mapTwo .nodeCode r (mapTwo .nodeCode s (.refl _)))

def three (gt : 3 < slot.arity) {q : Program 3}
    (a : compiled slot Δ b q) (r : compiled slot Δ x f) (s : compiled slot Δ y g)
    (t : compiled slot Δ z h) :
    compiled slot Δ (GateCode.threeArgs b x y z) (q.apply₃ f g h) :=
  compose (v := .cons f (.cons g (.cons h .nil))) gt a
    (mapTwo .nodeCode r (mapTwo .nodeCode s (mapTwo .nodeCode t (.refl _))))

def application {σ : Fin j → Term n} {v : Fin m → Term j}
    (a : compiled slot Δ b f)
    (r : ∀ i, Proof Δ (.eq (Pattern.expr σ (v i)) (slot.expr σ (v i)))) :
    Proof Δ (.eq (appCode (.numeral m) b (Pattern.args (fun i => Pattern.expr σ (v i))))
      (slot.expr σ (.app f v))) :=
  mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode a
    (argsEq (xs := fun i => Pattern.expr σ (v i)) (ys := fun i => slot.expr σ (v i)) r)))

end compiled

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot
