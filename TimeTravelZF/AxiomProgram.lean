import TimeTravelZF.ArityProgram
import TimeTravelZF.ProgramEval
import TimeTravelZF.FixedZF

set_option autoImplicit false

/-! Decode and render an axiom instance with primitive recursive programs. Fixed
axiom codes are built from formula constructors. A schema is rendered only if
its input is a formula scoped by the declared parameters and distinguished slots. -/

namespace TimeTravelZF.Arithmetic.Program

open Coding (node pair unpair)
open Stopping (two three)
open ZF (AxiomInstance Formula)

private def select {m : Nat} (q : Program m) : List (Program m) → Program m
  | [] => .zero m
  | x :: xs => ifZero.apply₃ q x (select (pred.apply₁ q) xs)

private theorem eval_select {m : Nat} (q : Program m) (xs : List (Program m)) (ρ : Fin m → Nat) :
    (select q xs).eval ρ = (xs.map (fun x ↦ x.eval ρ)).getD (q.eval ρ) 0 := by
  induction xs generalizing q with
  | nil => simp [select, List.getD, eval]
  | cons x xs ih =>
    simp only [select, app₃, eval_ifZero, ih, app₁, eval_pred, List.map_cons]
    cases q.eval ρ with
    | zero => rfl
    | succ i => simp [List.getD]

private def decodeFields (tag payload : Nat) : Option AxiomInstance :=
  match tag with
  | 0 => if payload = 0 then some .extensionality else none
  | 1 => if payload = 0 then some .empty else none
  | 2 => if payload = 0 then some .pairing else none
  | 3 => if payload = 0 then some .union else none
  | 4 => if payload = 0 then some .powerSet else none
  | 5 => if payload = 0 then some .infinity else none
  | 6 => if payload = 0 then some .regularity else none
  | 7 => (Formula.decode (unpair payload).2).map (.separation (unpair payload).1)
  | 8 => (Formula.decode (unpair payload).2).map (.replacement (unpair payload).1)
  | _ => none

private theorem node_eq_node {x y u v : Nat} : node x y = node u v ↔ x = u ∧ y = v := by
  constructor
  · intro h
    have coords := congrArg (fun n ↦ unpair (n - 1)) h
    simpa [node] using coords
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem pair_eq_payload {x y p : Nat} : pair x y = p ↔
    x = (unpair p).1 ∧ y = (unpair p).2 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h, k⟩
    rw [h, k, Coding.pair_unpair]

private theorem decode_node (tag payload : Nat) :
    AxiomInstance.decode (node tag payload) = decodeFields tag payload := by
  apply Option.eq_of_eq_some
  intro I
  rw [AxiomInstance.decode_some]
  cases I <;> rcases tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | t <;>
    simp [decodeFields, AxiomInstance.code, node_eq_node, pair_eq_payload, Option.map_eq_some_iff,
      Formula.decode_some, and_comm]
  all_goals simp [eq_comm]
  all_goals
    constructor
    · rintro ⟨sameCount, sameCode⟩
      exact ⟨_, ⟨rfl, sameCount⟩, sameCode⟩
    · rintro ⟨_, ⟨rfl, sameCount⟩, sameCode⟩
      exact ⟨sameCount, sameCode⟩

private def rendered : Option AxiomInstance → Nat
  | none => 0
  | some I => if I.WellScoped then I.formula.code else 0

private theorem rendered_fixed (payload : Nat) (I : AxiomInstance) (h : I.WellScoped) :
    rendered (if payload = 0 then some I else none) =
      if payload = 0 then I.formula.code else 0 := by
  by_cases hp : payload = 0 <;> simp [rendered, hp, h]

private theorem rendered_separation (n e : Nat) :
    rendered ((Formula.decode e).map (.separation n)) =
      match Formula.decode e with
      | none => 0
      | some A =>
        if A.Scoped (n + 1) then (Formula.close n (ZF.separationTemplate A)).code else 0 := by
  cases Formula.decode e <;> rfl

private theorem rendered_replacement (n e : Nat) :
    rendered ((Formula.decode e).map (.replacement n)) =
      match Formula.decode e with
      | none => 0
      | some A =>
        if A.Scoped (n + 2) then (Formula.close n (ZF.replacementTemplate A)).code else 0 := by
  cases Formula.decode e <;> rfl

private def fixedBranch (payload : Program 1) (A : Formula) : Program 1 :=
  ifZero.apply₃ payload (fixedZF 1 A) (.zero 1)

private theorem eval_fixedBranch (payload : Program 1) (A : Formula) (ρ : Fin 1 → Nat) :
    (fixedBranch payload A).eval ρ = if payload.eval ρ = 0 then A.code else 0 := by
  simp only [fixedBranch, app₃, eval_ifZero, eval_fixedZF]
  rfl

private def schemaBranch (renderer : Program 1) (close : Program 2) (extra : Nat)
    (payload : Program 1) : Program 1 :=
  let n := leftCode.apply₁ payload
  let e := rightCode.apply₁ payload
  let limit := add.apply₂ n (constNat 1 extra)
  ifZero.apply₃ (scopedZF.apply₂ limit e) (.zero 1) (close.apply₂ n (renderer.apply₁ e))

private theorem schema_result (template : Formula → Formula) (renderer : Program 1)
    (close : Program 2)
    (renderSpec : ∀ A, renderer.eval (Fin.cases A.code Fin.elim0) = (template A).code)
    (closeSpec : ∀ n A, close.eval (two n A.code) = (Formula.close n A).code)
    (extra n e : Nat) :
    (if scopedZF.eval (two (n + extra) e) = 0 then 0 else
      close.eval (two n (renderer.eval (Fin.cases e Fin.elim0)))) =
    match Formula.decode e with
    | none => 0
    | some A => if A.Scoped (n + extra) then (Formula.close n (template A)).code else 0 := by
  cases hm : Formula.decode e with
  | none =>
    have invalid : ¬ ∃ A : Formula, A.code = e ∧ A.Scoped (n + extra) := by
      rintro ⟨A, codeEq, _⟩
      have decoded := Formula.decode_some.mpr codeEq
      rw [hm] at decoded
      contradiction
    rw [(eval_scopedZF_zero _ _).mpr invalid, ite_eq_left rfl]
  | some A =>
    have codeEq := Formula.decode_some.mp hm
    change _ = if A.Scoped (n + extra) then (Formula.close n (template A)).code else 0
    by_cases hs : A.Scoped (n + extra)
    · rw [(eval_scopedZF _ _).mpr ⟨A, codeEq, hs⟩, ite_eq_right Nat.one_ne_zero, ite_eq_left hs,
        ← codeEq, renderSpec, closeSpec]
    · have invalid : ¬ ∃ B : Formula, B.code = e ∧ B.Scoped (n + extra) := by
        rintro ⟨B, equalCode, hScoped⟩
        have same : B = A := Option.some.inj ((Formula.decode_some.mpr equalCode).symm.trans hm)
        exact hs (same ▸ hScoped)
      rw [(eval_scopedZF_zero _ _).mpr invalid, ite_eq_left rfl, ite_eq_right hs]

private theorem eval_schemaBranch (template : Formula → Formula) (renderer : Program 1)
    (close : Program 2)
    (renderSpec : ∀ A, renderer.eval (Fin.cases A.code Fin.elim0) = (template A).code)
    (closeSpec : ∀ n A, close.eval (two n A.code) = (Formula.close n A).code)
    (extra : Nat) (payload : Program 1) (ρ : Fin 1 → Nat) :
    (schemaBranch renderer close extra payload).eval ρ =
      let n := (unpair (payload.eval ρ)).1
      let e := (unpair (payload.eval ρ)).2
      match Formula.decode e with
      | none => 0
      | some A => if A.Scoped (n + extra) then (Formula.close n (template A)).code else 0 := by
  simp only [schemaBranch, app₃, app₂, app₁, eval_ifZero, eval_constNat, eval_add,
    eval_leftCode, eval_rightCode]
  exact schema_result template renderer close renderSpec closeSpec extra _ _

private def fixed (p : Program 1) (i : AxiomInstance) :=
  fixedBranch p i.formula

private theorem eval_fixed (p : Program 1) (i : AxiomInstance) (hi : i.WellScoped)
    (ρ : Fin 1 → Nat) :
    (fixed p i).eval ρ = rendered (if p.eval ρ = 0 then some i else none) :=
  (eval_fixedBranch p i.formula ρ).trans (rendered_fixed _ i hi).symm

private def branches (sep repl : Program 1) (close : Program 2) (p : Program 1) :
    List (Program 1) :=
  [fixed p .extensionality, fixed p .empty, fixed p .pairing, fixed p .union,
    fixed p .powerSet, fixed p .infinity, fixed p .regularity,
    schemaBranch sep close 1 p, schemaBranch repl close 2 p]

private theorem branches_spec (sep repl : Program 1) (close : Program 2)
    (sepSpec : ∀ A, sep.eval (Fin.cases A.code Fin.elim0) = (ZF.separationTemplate A).code)
    (replSpec : ∀ A, repl.eval (Fin.cases A.code Fin.elim0) = (ZF.replacementTemplate A).code)
    (closeSpec : ∀ n A, close.eval (two n A.code) = (Formula.close n A).code)
    (x : Program 1) (ρ : Fin 1 → Nat) (t : Nat) :
    ((branches sep repl close x).map (fun y ↦ y.eval ρ)).getD t 0 =
      rendered (decodeFields t (x.eval ρ)) := by
  rcases t with _ | _ | _ | _ | _ | _ | _ | _ | _ | t
  · exact eval_fixed x .extensionality True.intro ρ
  · exact eval_fixed x .empty True.intro ρ
  · exact eval_fixed x .pairing True.intro ρ
  · exact eval_fixed x .union True.intro ρ
  · exact eval_fixed x .powerSet True.intro ρ
  · exact eval_fixed x .infinity True.intro ρ
  · exact eval_fixed x .regularity True.intro ρ
  · exact (eval_schemaBranch ZF.separationTemplate sep close sepSpec closeSpec 1 x ρ).trans
      (rendered_separation (unpair (x.eval ρ)).1 (unpair (x.eval ρ)).2).symm
  · exact (eval_schemaBranch ZF.replacementTemplate repl close replSpec closeSpec 2 x ρ).trans
      (rendered_replacement (unpair (x.eval ρ)).1 (unpair (x.eval ρ)).2).symm
  · rfl

private def axiomProgram (sep repl : Program 1) (close : Program 2) : Program 1 :=
  let input : Program 1 := .proj 0
  let tag := (leftCode.apply₁ pred).apply₁ input
  let payload := (rightCode.apply₁ pred).apply₁ input
  ifZero.apply₃ input (.zero 1) (select tag (branches sep repl close payload))

private theorem eval_axiomProgram (sep repl : Program 1) (close : Program 2)
    (sepSpec : ∀ A, sep.eval (Fin.cases A.code Fin.elim0) = (ZF.separationTemplate A).code)
    (replSpec : ∀ A, repl.eval (Fin.cases A.code Fin.elim0) = (ZF.replacementTemplate A).code)
    (closeSpec : ∀ n A, close.eval (two n A.code) = (Formula.close n A).code) (p : Nat) :
    (axiomProgram sep repl close).eval (Fin.cases p Fin.elim0) =
      rendered (AxiomInstance.decode p) := by
  have proj0 : (proj (n := 1) 0).eval (Fin.cases p Fin.elim0) = p := rfl
  rw [axiomProgram, app₃, eval_ifZero, proj0, eval_select,
    branches_spec sep repl close sepSpec replSpec closeSpec]
  simp only [app₁, proj0, eval_leftCode, eval_rightCode, eval_pred]
  cases p with
  | zero => rfl
  | succ p =>
    obtain ⟨tag, payload, hp⟩ : ∃ tag payload, p + 1 = node tag payload :=
      ⟨_, _, congrArg Nat.succ (Coding.pair_unpair p).symm⟩
    rw [hp, ite_eq_right (show node tag payload ≠ 0 from Coding.node_ne_nil tag payload),
      show node tag payload - 1 = pair tag payload from rfl, Coding.unpair_pair, decode_node]

/-- Render a well-scoped axiom instance code. Zero signals malformed or ill-scoped input. -/
def axiomCode : Program 1 :=
  axiomProgram separationCode replacementCode closeCode

theorem eval_axiomCode (p : Nat) :
    axiomCode.eval (Fin.cases p Fin.elim0) =
      match AxiomInstance.decode p with
      | none => 0
      | some I => if I.WellScoped then I.formula.code else 0 :=
  eval_axiomProgram separationCode replacementCode closeCode
    eval_separationCode eval_replacementCode eval_closeCode p

end TimeTravelZF.Arithmetic.Program
