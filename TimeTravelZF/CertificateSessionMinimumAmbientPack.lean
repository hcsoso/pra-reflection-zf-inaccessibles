import TimeTravelZF.CertificateSessionMinimumAmbient
import TimeTravelZF.CertificatePackedProject

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Template (Ambient)
open Template.Standard (Admissible)
variable {n m : Nat} {Δ : List (Formula n)}


namespace AmbientData
open PathFold.Packed.Vector (pack programFor)
open Pattern (Slots)

/-- The first two fields give the width and context. The third is
    available to the fixed controller. The rest give the arguments. -/
def vector (w g z : Term n) (σ : Slots n m) : Fin (m+3) → Term n :=
  Fin.cases w (Fin.cases g (Fin.cases z (σ 0)))

def packed (w g z : Term n) (σ : Slots n m) := pack (vector w g z σ)

def decoder (m : Nat) : AmbientData m where
  width := programFor (.var (n := m+3) 0)
  contextRaw := programFor (.var (n := m+3) 1)
  argument i := programFor (.var (n := m+3) i.succ.succ.succ)

def payload (m : Nat) := programFor (.var (n := m+3) 2)

variable (w g z : Term n) (σ : Slots n m)

def widthEq : Proof Δ (.eq (.unary (decoder m).width (packed w g z σ)) w) :=
  PathFold.Packed.Vector.recover (.var 0) (vector w g z σ)

def payloadEq : Proof Δ (.eq (.unary (payload m) (packed w g z σ)) z) :=
  PathFold.Packed.Vector.recover (.var 2) (vector w g z σ)

def contextEq (h : Proof Δ (envOk w g)) :
    Proof Δ (.eq (.unary (decoder m).context (packed w g z σ)) g) :=
  (decoder m).contextAt _ _ _ (widthEq w g z σ)
    (PathFold.Packed.Vector.recover (.var 1) (vector w g z σ)) h

def argumentEq (h : Admissible Δ σ w) (i : Fin m) :
    Proof Δ (.eq ((decoder m).slots (packed w g z σ) 0 i) (σ 0 i)) :=
  (decoder m).cellAt _ _ _ i (widthEq w g z σ)
    (PathFold.Packed.Vector.recover (.var i.succ.succ.succ) (vector w g z σ)) (h.valid 0 i)

end AmbientData
end TimeTravelZF.Arithmetic.Certificate.MinimumFold