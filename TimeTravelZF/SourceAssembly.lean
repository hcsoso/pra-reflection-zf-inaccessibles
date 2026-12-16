import TimeTravelZF.SourceTrace

/-! A correctness rule for a stack of already computed addresses.
Visiting the left child first makes its address the first result
when the recorded frames are processed in reverse. -/
set_option autoImplicit false
namespace TimeTravelZF.ZF.ScriptStack

/-- A result for a frame can be used above any stack of later results.
A successful expansion identifies the ordered children of the rule. -/
inductive Builds (combine : Frame → Nat → Nat) : List Frame → List Nat → Prop where
  | nil : Builds combine [] []
  | rule {fs : List Frame} {rs : List Nat} {f : Frame} {xs : List Frame} {vs : List Nat} {v : Nat}
      (children : expand f = some xs)
      (built : Builds combine xs vs)
      (tail : Builds combine fs rs)
      (localEq : ∀ rest : List Nat, combine f (Coding.listCode id (vs ++ rest)) =
        Coding.listCode id (v :: rest)) : Builds combine (f :: fs) (v :: rs)

theorem Builds.append {combine : Frame → Nat → Nat} {xs ys : List Frame} {vs ws : List Nat}
    (h : Builds combine xs vs) (g : Builds combine ys ws) :
    Builds combine (xs ++ ys) (vs ++ ws) := by
  induction h with
  | nil => exact g
  | rule children built tail localEq _ ih => exact .rule children built ih localEq

def assemble (combine : Frame → Nat → Nat) (log : List Frame) :=
  log.foldl (fun s f => combine f s) 0

theorem assemble_trace (combine : Frame → Nat → Nat) {xs : List Frame} {vs : List Nat}
    (built : Builds combine xs vs) {m : Nat} (bound : weight xs ≤ m)
    (log : List Frame) :
    assemble combine (trace m (some xs) log) =
      log.foldl (fun acc f => combine f acc) (Coding.listCode id vs) := by
  induction m generalizing xs vs log with
  | zero =>
    cases built with
    | nil => rfl
    | rule children _ _ _ =>
      have lt := (expand_spec children).1
      rw [weight] at bound
      omega
  | succ m ih =>
    cases built with
    | nil => rw [trace_empty]; rfl
    | @rule fs vs f cs ws v children sub tail eq =>
        have lt := (expand_spec children).1
        rw [weight] at bound
        have fuel : weight (cs ++ fs) ≤ m := by rw [weight_append]; omega
        rw [trace, step, children, Option.map_some, record, ih (sub.append tail) fuel]
        simp only [List.foldl_cons, eq]

end TimeTravelZF.ZF.ScriptStack
