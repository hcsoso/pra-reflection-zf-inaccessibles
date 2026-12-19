import TimeTravelZF.BoundaryCounterexample
import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedPositive

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Theory.Universal
open Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth
open Arithmetic Arithmetic.Program PRLogic PRA Arithmetic.Stopping
open Aux.Replay.Numeric.Internal
open Script Script.Scan Script.Counter PiOne TreeScan
open Script.Counter.Numerals Script.Counter.Evaluation

open ZFReduction.Prefix
variable {n k : Nat} {δ : Signed.Formula}
variable (b : Nat)

theorem liftChecked (xs : List (Term n)) (A : Signed.Formula) (p : Term n) :
    (checked b xs A p).weaken =
      checked b (xs.map (Term.rename Fin.succ)) A (p.rename Fin.succ) := by
  simp only [checked,target,Formula.weaken,Formula.rename,Term.rename_binary,liftPacked,
    liftNum,Term.rename_one]

def resources (xs : List (Term n)) (A : Signed.Formula) (p : Term n) :=
  [checked b xs A p,PiOne.consistent (Start.data b) n]

theorem liftResources (xs : List (Term n)) (A : Signed.Formula) (p : Term n) :
    (resources b xs A p).map Formula.weaken =
      resources b (xs.map (Term.rename Fin.succ)) A (p.rename Fin.succ) := by
  simp only [resources,List.map_cons,List.map_nil,liftChecked,PiOne.liftCon]

def base (xs ws : List (Term n)) (p : Term n) (h : Graph.Bounded.Matrix δ)
    (ok : (all ws.length δ).arity ≤ xs.length) :
    Proof (resources b xs (all ws.length δ) p) (NumberTerms.formula (ws.reverse ++ xs.reverse) δ) := by
  let P := NumberTerms.formula (ws.reverse ++ xs.reverse) δ
  let Γ := P.neg :: resources b xs (all ws.length δ) p
  let sub := build h xs.reverse ws (by rw [List.length_reverse]; exact ok)
  have yes : Proof Γ (checked b xs (all ws.length δ) p) := .logical (.premise (.succ .zero))
  have fail : Proof Γ P.neg := .logical (.premise .zero)
  have bad := conflict b ok sub yes fail
  refine .impElim (.peirce (B := .falsum)) (.impIntro (.absurd ?_))
  exact .impElim (PiOne.rejectAt (d := (Start.data b)) _ (.succ (.succ .zero))) bad

/-- The arithmetic eigenvariable is appended to the list of witnesses
in opening order. The tuple checked by the set theory consists of xs alone. -/
def prove (h : Graph.Bounded.Matrix δ) (r : Nat) (xs ws : List (Term n)) (p : Term n)
    (ok : (all (ws.length+r) δ).arity ≤ xs.length) :
    Proof (resources b xs (all (ws.length+r) δ) p)
      (NumberTerms.formula (ws.reverse ++ xs.reverse) (all r δ)) := by
  induction r generalizing n with
  | zero => exact base b xs ws p h ok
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


theorem rootChecked (k : Nat) (A : Signed.Formula) :
    Theory.premise b k A = checked b (Reflection.variables k).reverse A (.var 0) := by
  change Formula.eq (.binary (Theory.check b) (.var 0)
    (.binary .conclusionAt (.numeral A.code)
      ((Reflection.variables k).foldl (fun b x => Term.binary .nodeCode x b) .zero))) .one = _
  rw [packOrder]
  rfl

/-- All proof and parameter variables are bound inside the object
deduction. The reduction makes no semantic assumption on the tower theory. -/
def fromConsistency (r : Nat) (h : Graph.Bounded.Matrix δ) (ok : (all r δ).arity ≤ k) :
    Proof [] (.imp (Theory.consistency b) (Theory.reflection b k (all r δ))) := by
  refine .impIntro (PiOne.bindParams (Start.data b) k (Theory.matrix b k (all r δ))
    (.allIntro ?_))
  simp only [List.map_cons,List.map_nil,PiOne.liftCon]
  refine .impIntro ?_
  rw [rootChecked]
  have sub := prove b h r (Reflection.variables k).reverse [] (.var 0)
    (by simpa only [List.length_reverse,Reflection.variables,List.length_ofFn,List.length_nil,
      Nat.zero_add] using ok)
  simp only [List.reverse_nil,List.nil_append,List.reverse_reverse,List.length_nil,Nat.zero_add] at sub
  exact sub


def piOneInPRA (run : Start.Refutations b) (r : Nat) (h : Graph.Bounded.Matrix δ)
    (ok : (all r δ).arity ≤ k) :
    Proof [] (.imp (Start.stopping b) (Theory.reflection b k (all r δ))) :=
  .impIntro (.impElim (PRA.under _ (fromConsistency b r h ok))
    (.impElim (PRA.under _ (Start.sound run)) (.logical (.premise .zero))))

def zeroPiOne (r : Nat) (h : Graph.Bounded.Matrix δ) (ok : (all r δ).arity ≤ k) :
    Proof [] (.imp (Start.stopping 0) (Theory.reflection 0 k (all r δ))) :=
  piOneInPRA 0 Start.zf r h ok

def positivePiOne {j : Nat} {d : Loaded.SourceData} {cells : Term 2}
    (start : Loaded.obligations j d cells) (r : Nat) (h : Graph.Bounded.Matrix δ)
    (ok : (all r δ).arity ≤ k) :
    Proof [] (.imp (Loaded.stopping (j+1) (Loaded.image j d))
      (Theory.reflection (j+1) k (all r δ))) :=
  .impIntro (.impElim (PRA.under _ (fromConsistency (j+1) r h ok))
    (.impElim (PRA.under _ (Loaded.consistentPositive start)) (.logical (.premise .zero))))

end TimeTravelZF.Inaccessible.Theory.Universal
