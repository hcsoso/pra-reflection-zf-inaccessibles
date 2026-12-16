import TimeTravelZF.ReplayRecurrences

/-! The two formula keys in a minimum instruction are independent of the
current frame. The value of the numerical term, the two evidences and the
size of the stack are computed afresh at each visit. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.MinPlan
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game Lowering Plans

/-- The encoder receives the source operands and the two compiled keys. -/
def encode : Program 3 :=
  fixed 26 (mk (.proj 0) (mk (.proj 1) (.proj 2)))

theorem eval_encode (A : F) (t : Num) :
    encode.eval (three (pair (formulaCode A) t.code) (formulaCode (A.instN t))
      (formulaCode (leastNumber A).neg)) = instruction (.least A t) := by
  simp only [encode, fixed, mk, app₂, project, first₃, second₃, last₃,
    eval_constNat, eval_nodeCode, eval_pairCode, instruction]

def readInputs : Program 3 :=
  let keys := rightCode.apply₁ payload
  let term := rightCode.apply₁ (leftCode.apply₁ payload)
  let frame := leftCode.apply₁ (.proj 2 : Program 3)
  let k := numberAt.apply₂ frame term
  mk (mk k frame) (mk (get (leftCode.apply₁ keys)) (get (rightCode.apply₁ keys)))

def data (k : Nat) (w : Frame) (p d : Evidence) :=
  pair (pair k (frameCode w)) (pair (evidenceCode p) (evidenceCode d))

theorem eval_readInputs (N : Nat) (z : Config) (w : Frame) {Γ : Ctx} {xs : Slots}
    {A : F} {t : Num} {B C : Body} {p d : Evidence}
    (hp : xs[slot (A.instN t) Γ]? = some (B,p))
    (hd : xs[slot (leastNumber A).neg Γ]? = some (C,d)) :
    readInputs.eval (prepareInput N z (.least A t) Γ w xs) = data (t.eval w.nums) w p d := by
  simp only [readInputs, prepareInput, instruction, data, mk, Plans.get, payload, app₁, app₂, app₃,
    project, second₃, last₃, eval_bodyP, body_node, eval_leftCode, eval_rightCode,
    unpair_pair, eval_pairCode, eval_numberAt, eval_readSlot hp, eval_readSlot hd]

def buildWith (stack : Program 2) (select : Program 3) : Program 3 :=
  let k := leftCode.apply₁ (.proj 1 : Program 3)
  let frame := rightCode.apply₁ (.proj 1 : Program 3)
  let p := leftCode.apply₁ (.proj 2 : Program 3)
  let d := rightCode.apply₁ (.proj 2 : Program 3)
  let count := inc k 2
  let width := add.apply₂ widthP count
  let deps := stack.apply₂ (inc k 1) (mk d (mk width frame))
  mk (cons (drawP base count) (lit 0)) (select.apply₃ deps k p)

theorem eval_buildWith (stack : Program 2) (select : Program 3) (x n k : Nat)
    (w : Frame) (p d : Evidence) :
    (buildWith stack select).eval (three (pair x n) (pair k (frameCode w))
      (pair (evidenceCode p) (evidenceCode d))) =
    pair (tape [.draw x (k+2)]) (select.eval (three
      (stack.eval (two (k+1) (env (n+(k+2)) w d))) k (evidenceCode p))) := by
  simp only [buildWith, env, mk, cons, drawP, fixed, inc, base, lit, widthP, app₁, app₂,
    app₃, project, first₃, second₃, last₃, eval_constNat, eval_leftCode, eval_rightCode,
    unpair_pair, eval_add, eval_nodeCode, eval_pairCode]
  rfl

def joinInputs (read buildP : Program 3) :=
  buildP.apply₃ (.proj 0) (leftCode.apply₁ read) (rightCode.apply₁ read)

theorem eval_joinInputs (read buildP : Program 3) (ρ : Fin 3 → Nat) {a b : Nat}
    (h : read.eval ρ = pair a b) :
    (joinInputs read buildP).eval ρ = buildP.eval (three (ρ 0) a b) := by
  simp only [joinInputs, app₃, app₁, project, h, eval_leftCode, eval_rightCode, unpair_pair]

def plan := joinInputs readInputs (buildWith stackCode ReturnPlan.selectPlan)

theorem start_block {N pc : Nat} {P : List Site} {z u : Config} {batch : List Move}
    {A : F} {t : Num} {Γ : Ctx} {w : Frame} {xs : Slots}
    (ok : run N (seed N) z.history = some z.board)
    (hc : z.control = .proof (.least A t) Γ w xs pc)
    (out : Least.start P N z Γ w xs A t = some u) (ext : u.history = z.history ++ batch) :
    (prepared plan).eval (inputs N P z) = pair (tape batch) (annotation u) := by
  simp only [Least.start, bind, Option.bind_eq_some_iff, send_same] at out
  obtain ⟨⟨B,p⟩,hp,⟨C,d⟩,hd,s,drawn,c,sel,done⟩ := out
  obtain ⟨e,a,eq,hcall⟩ := ReturnPlan.eval_selectPlan sel
  have read := eval_readInputs N z w hp hd
  unfold data at read
  rw [eval_prepared _ _ ok hc, plan, eval_joinInputs _ _ _ read]
  simp only [prepareInput, first₃, eval_buildWith, eval_startStack N z.board
    (retained N (seed N) z.history 0) (t.eval w.nums) w A d, eq]
  refine resume_after ?_ hcall done ext
  simp only [run, step, drawn, Option.bind_some]

end TimeTravelZF.Aux.Replay.Numeric.MinPlan
