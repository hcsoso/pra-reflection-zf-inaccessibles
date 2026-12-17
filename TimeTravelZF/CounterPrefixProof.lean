import TimeTravelZF.CounterPrefixTuple
set_option autoImplicit false
namespace TimeTravelZF.ZFReduction
open Arithmetic Arithmetic.Program PRLogic PRA Arithmetic.Stopping
open Aux.Replay.Numeric.Internal
open Script Script.Scan Script.Counter PiOne TreeScan
open Script.Counter.Numerals Script.Counter.Evaluation

namespace Prefix
variable {n k : Nat} {δ : Signed.Formula}

theorem liftNum (k : Nat) : (Term.numeral (n := n) k).rename Fin.succ = Term.numeral k := by
  induction k with
  | zero => exact Term.rename_zero _
  | succ k ih => rw [Term.numeral,Term.rename_unary,ih]; rfl

theorem liftPacked (xs : List (Term n)) :
    (packedRev xs).rename Fin.succ = packedRev (xs.map (Term.rename Fin.succ)) := by
  induction xs with
  | nil => exact Term.rename_zero _
  | cons x xs ih =>
    simp only [packedRev,TreeScan.push,Term.rename_binary,List.map_cons,ih]

theorem liftChecked (xs : List (Term n)) (A : Signed.Formula) (p : Term n) :
    (checked xs A p).weaken =
      checked (xs.map (Term.rename Fin.succ)) A (p.rename Fin.succ) := by
  simp only [checked,target,Formula.weaken,Formula.rename,Term.rename_binary,liftPacked,
    liftNum,Term.rename_one]

def resources (xs : List (Term n)) (A : Signed.Formula) (p : Term n) :=
  [checked xs A p,PiOne.consistent replayData n]

theorem liftResources (xs : List (Term n)) (A : Signed.Formula) (p : Term n) :
    (resources xs A p).map Formula.weaken =
      resources (xs.map (Term.rename Fin.succ)) A (p.rename Fin.succ) := by
  simp only [resources,List.map_cons,List.map_nil,liftChecked,PiOne.liftCon]

def base (xs ws : List (Term n)) (p : Term n) (h : Graph.Bounded.Matrix δ)
    (ok : (all ws.length δ).arity ≤ xs.length) :
    Proof (resources xs (all ws.length δ) p) (NumberTerms.formula (ws.reverse ++ xs.reverse) δ) := by
  let P := NumberTerms.formula (ws.reverse ++ xs.reverse) δ
  let Γ := P.neg :: resources xs (all ws.length δ) p
  let sub := build h xs.reverse ws (by rw [List.length_reverse]; exact ok)
  have yes : Proof Γ (checked xs (all ws.length δ) p) := .logical (.premise (.succ .zero))
  have fail : Proof Γ P.neg := .logical (.premise .zero)
  have bad := conflict ok sub yes fail
  refine .impElim (.peirce (B := .falsum)) (.impIntro (.absurd ?_))
  exact .impElim (PiOne.rejectAt (d := replayData) _ (.succ (.succ .zero))) bad

/-- The arithmetic eigenvariable is appended to the list of witnesses
in opening order. The tuple checked by ZF consists of xs alone. -/
def prove (h : Graph.Bounded.Matrix δ) (r : Nat) (xs ws : List (Term n)) (p : Term n)
    (ok : (all (ws.length+r) δ).arity ≤ xs.length) :
    Proof (resources xs (all (ws.length+r) δ) p)
      (NumberTerms.formula (ws.reverse ++ xs.reverse) (all r δ)) := by
  induction r generalizing n with
  | zero => exact base xs ws p h ok
  | succ r ih =>
    let ys := xs.map (Term.rename Fin.succ)
    let vs := ws.map (Term.rename Fin.succ) ++ [Term.var 0]
    have size : vs.length + r = ws.length + (r+1) := by
      simp only [vs,List.length_append,List.length_map,List.length_cons,List.length_nil]
      omega
    have room : (all (vs.length+r) δ).arity ≤ ys.length := by
      rw [size,show ys.length = xs.length from List.length_map _]
      exact ok
    have next := ih ys vs (p.rename Fin.succ) room
    rw [size] at next
    have order : vs.reverse ++ ys.reverse = NumberTerms.under (ws.reverse ++ xs.reverse) := by
      simp only [vs,ys,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
        List.cons_append,NumberTerms.under,List.map_append,List.map_reverse]
    rw [order] at next
    let B := NumberTerms.formula (NumberTerms.under (ws.reverse ++ xs.reverse)) (all r δ)
    change Proof _ (.imp (.ex B.neg) .falsum)
    refine .impIntro (.exElim (.logical (.premise .zero)) ?_)
    rw [List.map_cons,liftResources]
    exact .impElim (.logical (.premise .zero)) (embed next (.skip _ (.skip _ (.ident _))))

end Prefix
end TimeTravelZF.ZFReduction
