import TimeTravelZF.CertificateFamilyExtension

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


open JournalExtension (book)
variable {p x : Term n} (hp : ∀ u, Proof Δ (well (.unary .succ u) p))
    (ha : ∀ u, Proof Δ (well (.unary .succ u) a))

def ledger : Family Δ 29 :=
  (records hp ha).select (fun _ => 10)

def ledgerAt (ctx : Proof Δ (envOk w g)) {u : Fin 29 → Term n}
    (v : ∀ i, Proof Δ (expression w (u i))) (hx : Proof Δ (expression w x))
    (e : HistoryRow L Δ w g (equals x (u 10)))
    (src : HistoryRow L Δ w g (book x p a)) :
    HistoryRow L Δ w g ((ledger hp ha).atArgs u) := by
  have empty : ∀ i, Proof Δ (expression w (Fin.elim0 i)) := fun i => Fin.elim0 i
  have l := recordsAt hp ha (directValid (frontOk hx empty)).stable
  let moved := (records hp ha).transportHistory ctx empty hx (v 10) e (src.cast l.symmEq)
  have eq : front (u 10) Fin.elim0 = (fun _ : Fin 1 => u 10) := by
    funext i
    exact Fin.cases rfl (fun j => Fin.elim0 j) i
  unfold ledger
  rw [selectAt,← eq]
  exact moved

variable (k : Nat) (credit file : Family Δ 29)

def frontData : Family Δ 29 :=
  (plain (FamilyCode.ready k)).pair ((plain (FamilyCode.grade k)).pair
    ((ledger hp ha).pair (credit.pair (plain (FamilyCode.moving k)))))

def backData : Family Δ 29 :=
  ((plain (FamilyCode.physical k)).pair (file.pair (plain (FamilyCode.pages k)))).pair
    (plain (FamilyCode.checks k))

def controllerData : Family Δ 29 := (frontData hp ha k credit).pair (backData k file)

def assembleData (ctx : Proof Δ (envOk w g)) {u : Fin 29 → Term n}
    (v : ∀ i, Proof Δ (expression w (u i))) (hx : Proof Δ (expression w x))
    (e : HistoryRow L Δ w g (equals x (u 10)))
    (src : HistoryRow L Δ w g (book x p a))
    (ready : HistoryRow L Δ w g (Pattern.form (direct u) (FamilyCode.ready k)))
    (grade : HistoryRow L Δ w g (Pattern.form (direct u) (FamilyCode.grade k)))
    (paid : HistoryRow L Δ w g (credit.atArgs u))
    (moving : HistoryRow L Δ w g (Pattern.form (direct u) (FamilyCode.moving k)))
    (physical : HistoryRow L Δ w g (Pattern.form (direct u) (FamilyCode.physical k)))
    (journal : HistoryRow L Δ w g (file.atArgs u))
    (pages : HistoryRow L Δ w g (Pattern.form (direct u) (FamilyCode.pages k)))
    (checks : HistoryRow L Δ w g (Pattern.form (direct u) (FamilyCode.checks k))) :
    HistoryRow L Δ w g ((controllerData hp ha k credit file).atArgs u) := by
  have log := ledgerAt hp ha ctx v hx e src
  unfold controllerData frontData backData
  refine join _ _ ctx v ?_ ?_
  · exact join _ _ ctx v ready (join _ _ ctx v grade (join _ _ ctx v log (join _ _ ctx v paid moving)))
  · exact join _ _ ctx v (join _ _ ctx v physical (join _ _ ctx v journal pages)) checks

end Family
end TimeTravelZF.Arithmetic.Certificate.Template.Bundle