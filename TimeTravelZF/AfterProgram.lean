import TimeTravelZF.DirectProgram

/-! A deferred return must be evaluated on the board after the preparatory
moves. The final trip comes first on the newest-first tape. -/
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric
open Arithmetic Arithmetic.Program Arithmetic.Program.Batch Coding Stopping Game Lowering

def request (h : List Move) (d e : Evidence) :=
  pair (tape h) (pair (evidenceCode d) (evidenceCode e))

private def afterWith (runP invokeP : Program 3) (join : Program 2) : Program 3 :=
  let env : Program 3 := .proj 1
  let q : Program 3 := .proj 2
  let batch := leftCode.apply₁ q
  let state := runP.apply₃ (.proj 0) (rightCode.apply₁ env) batch
  let out := invokeP.apply₃ (leftCode.apply₁ env) (pred.apply₁ state) (rightCode.apply₁ q)
  pairCode.apply₂ (join.apply₂ batch (leftCode.apply₁ out)) (rightCode.apply₁ out)

private theorem eval_afterWith (runP invokeP : Program 3) (join : Program 2)
    (N P s h q : Nat) :
    (afterWith runP invokeP join).eval (three N (pair P s) (pair h q)) =
      let u := runP.eval (three N s h)
      let out := invokeP.eval (three P (u-1) q)
      pair (join.eval (two h (unpair out).1)) (unpair out).2 := by
  simp only [afterWith, app₁, app₂, app₃, project, first₃, second₃, last₃, eval_leftCode,
    eval_rightCode, unpair_pair, eval_pred, eval_pairCode]

def afterCode := afterWith runBlock invoke extend

theorem eval_afterCode {N : Nat} {P : List Site} {s u : State} {h : List Move}
    {d e : Evidence} {o : Output} (play : run N s h = some u)
    (out : (call N u d e).bind (dispatch P) = some o) :
    afterCode.eval (three N (pair (rows P) (s.code+1)) (request h d e)) =
      pair (tape (h ++ [o.move])) (controlCode address o.next) := by
  have inv := (eval_invoke address out).1
  unfold rows at *
  rw [afterCode, request, eval_afterWith, eval_runBlock, play]
  simp only [Arithmetic.Program.Replay.saved, Nat.add_sub_cancel, inv, outputCode,
    unpair_pair, eval_extend]

def requestFor (moves : List Move) (Γ : Ctx) (xs : Slots) (A : F) (e : Evidence) :=
  pair (tape moves) (pair
    (readSlot.eval (three (listCode formulaCode Γ) (slotsCode xs) (formulaCode A.neg)))
    (evidenceCode e))

theorem eval_finish {N : Nat} {P : List Site} {s : State} {z u : Config}
    {moves batch : List Move} {Γ : Ctx} {xs : Slots} {A : F} {e : Evidence} {L : Ledger}
    (play : run N z.board moves = some s)
    (out : finish P N s L (z.history ++ moves) Γ xs A e = some u)
    (ext : u.history = z.history ++ batch) :
    afterCode.eval (three N (pair (rows P) (z.board.code+1)) (requestFor moves Γ xs A e)) =
      pair (tape batch) (annotation u) := by
  simp only [finish, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at out
  obtain ⟨d,hd,c,hc,o,ho,rfl⟩ := out
  change z.history ++ moves ++ [o.move] = z.history ++ batch at ext
  rw [List.append_assoc] at ext
  have same (a : Evidence) : a.send id = a := by
    induction a using Evidence.send.induct <;> simp_all only [Evidence.send, List.map_id, id_eq]
  rw [same] at hc
  rw [requestFor, eval_readSlot hd, ← List.append_cancel_left ext]
  exact eval_afterCode play (Option.bind_eq_some_iff.mpr ⟨c,hc,ho⟩)

/-- Preparation receives the retained base and width, instruction and
context, and the current frame and slots. -/
def prepareInput (N : Nat) (z : Config) (t : Tree) (Γ : Ctx) (w : Frame) (xs : Slots) :=
  three (pair (retained N (seed N) z.history 0) z.board.now.dots.length)
    (pair (instruction t) (listCode formulaCode Γ)) (pair (frameCode w) (slotsCode xs))

private def prepareWith (base : Program 2) (width : Program 1) (prep afterP : Program 3) :
    Program 3 :=
  let z : Program 3 := .proj 2
  let board := leftCode.apply₁ (rightCode.apply₁ z)
  let s := pred.apply₁ board
  let c := rightCode.apply₁ (rightCode.apply₁ z)
  let metaData := rightCode.apply₁ (tagP (tagP (leftCode.apply₁ c)))
  let first := pairCode.apply₂ (base.apply₂ s (leftCode.apply₁ z)) (width.apply₁ s)
  let q := prep.apply₃ first metaData (rightCode.apply₁ c)
  afterP.apply₃ (.proj 0) (pairCode.apply₂ (.proj 1) board) q

private theorem prepare_eq (base : Program 2) (width : Program 1) (prep afterP : Program 3)
    (N P s h i pc w xs : Nat) :
    (prepareWith base width prep afterP).eval
      (three N P (pair h (pair (s+1) (pair (node i pc) (pair w xs))))) =
    afterP.eval (three N (pair P (s+1)) (prep.eval (three
      (pair (base.eval (two s h)) (width.eval (Fin.cases s Fin.elim0)))
      (unpair (tag i)).2 (pair w xs)))) := by
  simp only [prepareWith, app₁, app₂, app₃, eval_tagP, project, first₃, second₃, last₃,
    eval_leftCode, eval_rightCode, unpair_pair, eval_pairCode, eval_pred, Nat.add_sub_cancel, tag_node]

def prepared (prep : Program 3) := prepareWith retainedBase boardWidth prep afterCode

theorem eval_prepared (prep : Program 3) (P : List Site) {N pc : Nat} {z : Config}
    {t : Tree} {Γ : Ctx} {w : Frame} {xs : Slots}
    (ok : run N (seed N) z.history = some z.board) (hc : z.control = .proof t Γ w xs pc) :
    (prepared prep).eval (inputs N P z) =
      afterCode.eval (three N (pair (rows P) (z.board.code+1))
        (prep.eval (prepareInput N z t Γ w xs))) := by
  have eq : (unpair (tag (address t Γ))).2 = pair (instruction t) (listCode formulaCode Γ) := by
    cases t <;> simp only [address, cell, tag_node, unpair_pair]
  rw [prepared, inputs, pack, annotation, hc, controlCode, prepare_eq, eq, eval_boardWidth,
    eval_retainedBase ok]
  rfl

end TimeTravelZF.Aux.Replay.Numeric
