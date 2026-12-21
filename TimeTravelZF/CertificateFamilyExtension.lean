import TimeTravelZF.CertificateFamilyHistoryPack

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Bundle
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Parameter (Slot)
open Pattern (Slots extend)
open Standard (Admissible Stable)
open ClaimCode.Path.ArithmeticRead (direct directValid)
variable {n m j : Nat} {Δ : List (Formula n)} {w g : Term n}
variable {σ τ : Slots n m} {xs ys : Fin m → Term n}
set_option maxHeartbeats 1800000

open Walk (Action)
open Maximal (existsCode)
open Alignment (EqualAt)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (up freshOk)
open Recover (fresh)
variable {r : Action n} {c : Nat} {t a : Term n} {L : HistoryInduction.Language}

namespace Family


open Inaccessible.Induction (language)
open Parameter.Procedure (budget)
variable {k : Nat}

def transition (k : Nat) : Formula 5 :=
  .eq (.binary (language k).proper (.var 1) (.var 0)) .one

def legalNext (k : Nat) : Formula 5 :=
  .eq (.binary (language k).legal (budget k (.var 2) (.var 3)) (.var 0)) .one

def skipOld : Fin 4 → Fin 5 := Fin.cases 0 (Fin.cases 2 (Fin.cases 3 (Fin.cases 4 Fin.elim0)))

def propertyAt (k : Nat) (A : Family Δ 29) := (A.along (Layout.pattern k)).someValue

def extensionBody (k : Nat) (A : Family Δ 29) :=
  (plain (Δ := Δ) (transition k)).pair
    ((plain (Δ := Δ) (legalNext k)).pair ((A.propertyAt k).select skipOld))

def extension (k : Nat) (A : Family Δ 29) := (A.extensionBody k).someValue

def showExtension (A : Family Δ 29) (ctx : Proof Δ (envOk w g))
    {u : Fin 4 → Term n} {z : Term n}
    (v : ∀ i, Proof Δ (expression w (u i))) (ht : Proof Δ (expression w t))
    (hz : Proof Δ (expression w z))
    (edge : HistoryRow L Δ w g ((plain (Δ := Δ) (transition k)).atArgs (front t u)))
    (legal : HistoryRow L Δ w g ((plain (Δ := Δ) (legalNext k)).atArgs (front t u)))
    (contents : HistoryRow L Δ w g (A.atArgs (fun i =>
      Pattern.expr (front z (fun j => front t u (skipOld j))) (Layout.pattern k i)))) :
    HistoryRow L Δ w g ((A.extension k).atArgs u) := by
  let next := fun j => front t u (skipOld j)
  have nv : ∀ i, Proof Δ (expression w (next i)) := fun i => frontOk ht v (skipOld i)
  let r := contents.cast (A.alongAt (Layout.pattern k) (frontOk hz nv)).symmEq
  let saved := (A.along (Layout.pattern k)).packHistory ctx nv hz r
  let moved := saved.cast ((A.propertyAt k).atSelect skipOld (frontOk ht v)).symmEq
  let both := (plain (Δ := Δ) (legalNext k)).join ((A.propertyAt k).select skipOld) ctx (frontOk ht v) legal moved
  let allFacts := (plain (Δ := Δ) (transition k)).join
    ((plain (Δ := Δ) (legalNext k)).pair ((A.propertyAt k).select skipOld)) ctx (frontOk ht v) edge both
  exact (A.extensionBody k).packHistory ctx v ht allFacts

end Family
end TimeTravelZF.Arithmetic.Certificate.Template.Bundle