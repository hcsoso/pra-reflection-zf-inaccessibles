import TimeTravelZF.MultiAfter

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Multi
open Script.Scan Anchor Lowering Exit Reindex
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs frame deps arg ctx f batch out past pivot : Term n}

def current := rightCode.apply₁ (rightCode.apply₁ (Program.proj (n := 3) 2))
def headP := leftCode.apply₁ current
def codeP := opcode.apply₁ current
def pr (N p g s c : Term n) := input N p (Anchor.packed g s c)

structure Route (Δ : List (Formula n)) (ys : Fin 3 → Term n) (q : Nat) where
  head : Proof Δ (nonzeroTerm (.app headP ys))
  op : Proof Δ (.eq (.app codeP ys) (.numeral q))

def route (N p g s shape : Term n) (q : Nat) (d ctx l r pc w xs : Term n) :
    Route Δ (pr N p g s (ctl shape q d ctx l r pc w xs)) q := by
  let c := ctl shape q d ctx l r pc w xs
  let ys := pr N p g s c
  have z : Proof Δ (.eq (.app (.proj 2) ys) (Anchor.packed g s c)) := .equation (.proj 2 ys)
  have read := secondField (secondField z)
  exact ⟨liveEq (unaryComp .leftCode _ ys read).symmEq (liveControl _ _ _ _ _ _ _ _ _),
    (unaryComp opcode _ ys read).eqTrans (project _ _ _ _ _ _ _ _ _).tag⟩

variable {ys : Fin 3 → Term n} {q : Nat} {runP rest : Program 3}

def Route.hit (h : Route Δ ys q) (e : Proof Δ (.eq (.app runP ys) a)) :
    Proof Δ (.eq (.app (atInstruction q runP rest) ys) a) :=
  takeSucc _ _ _ ys (Proof.impElim (zeroCases _) h.head)
    (Orient.selectYes (Orient.equalYes h.op (numeralEquation ys q)) e)

def Route.miss (h : Route Δ ys q) (i : Nat) (ne : q ≠ i)
    (e : Proof Δ (.eq (.app rest ys) a)) :
    Proof Δ (.eq (.app (atInstruction i runP rest) ys) a) :=
  takeSucc _ _ _ ys (Proof.impElim (zeroCases _) h.head)
    (Orient.selectNo (Orient.equalNo h.op (numeralEquation ys i) (Anchor.distinct _ _ ne)) e)

def Route.draw (h : Route Δ ys q) (lo : 17 ≤ q) (hi : q < 22)
    (e : Proof Δ (.eq (.app Reindex.extra ys) a)) :
    Proof Δ (.eq (.app Numeric.execute ys) a) := by
  have eq10 : Proof Δ (.eq (.app codeP ys) (.numeral (10 + (q-10)))) := by
    rw [show 10 + (q-10) = q by omega]; exact h.op
  have eq17 : Proof Δ (.eq (.app codeP ys) (.numeral (17 + (q-17)))) := by
    rw [show 17 + (q-17) = q by omega]; exact h.op
  exact takeSucc _ _ _ ys (Proof.impElim (zeroCases _) h.head)
    (skipLt 10 (q-10) _ eq10 (skipLt 17 (q-17) _ eq17 (underLimit 22 hi _ h.op e)))

def Route.supply (h : Route Δ ys 23) (e : Proof Δ (.eq (.app Reindex.extra ys) a)) :
    Proof Δ (.eq (.app Numeric.execute ys) a) :=
  takeSucc _ _ _ ys (Proof.impElim (zeroCases _) h.head)
    (skipLt 10 13 _ h.op (skipLt 17 6 _ h.op (skipLt 22 1 _ h.op
      (skipLt 23 0 _ h.op (takeLt 23 _ h.op e)))))

end TreeScan.Travel.Multi

end TimeTravelZF.Aux.Replay.Numeric.Internal
