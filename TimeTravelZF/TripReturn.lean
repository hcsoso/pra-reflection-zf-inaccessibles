import TimeTravelZF.TripBlock

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel
open Script.Scan Arithmetic.Program.Batch
variable {s N x z y t j a b c d u v w : Term n}
variable {xs : Fin 3 → Term n} {p q r : Program 3}

def denial (y t frame deps : Term n) := Env.frozen 6 y t (pair frame deps)
def call (s code arg : Term n) := Term.ternary callCode s code arg
def runCall (N s code arg : Term n) :=
  Term.ternary runBlock N (.unary .succ s) (fst (call s code arg))
def restored (frame deps arg j : Term n) :=
  pair frame (push (.binary sendCode arg (.unary .succ j)) deps)

def Return.execute (h : Return Δ N s y t j a d u v w) (frame deps arg : Term n) :
    Proof Δ (.conj
      (.eq (runCall N s (denial y t frame deps) arg) (.unary .succ (result s a d u v j t)))
      (.eq (snd (call s (denial y t frame deps) arg)) (restored frame deps arg j))) := by
  have eq := Env.returnEq (Δ := Δ) s y t frame deps arg
  have tapeEq := ((mapOne .leftCode eq).eqTrans (pairFields.left _ _)).eqTrans h.tape
  have data := (mapOne .rightCode eq).eqTrans (pairFields.right _ _)
  have shifted := mapTwo sendCode (.refl arg) h.width
  exact .conjIntro ((mapThree runBlock (.refl _) (.refl _) tapeEq).eqTrans (block h.guards))
    (data.eqTrans (mapTwo .pairCode (.refl _) (mapTwo .nodeCode shifted (.refl _))))

def Return.shifted {k : Term n}
    (h : Return Δ N s (.binary .add k y) (.binary .add k t) j a d u v w)
    (frame deps arg : Term n) :
    Proof Δ (.conj
      (.eq (runCall N s (.binary sendCode (denial y t frame deps) k) arg)
        (.unary .succ (result s a d u v j (.binary .add k t))))
      (.eq (snd (call s (.binary sendCode (denial y t frame deps) k) arg))
        (restored frame deps arg j))) := by
  have e := mapThree callCode (Proof.refl (Δ := Δ) s) (Env.sendSaved y t frame deps k) (.refl arg)
  have ok := h.execute frame deps arg
  exact .conjIntro ((mapThree runBlock (.refl _) (.refl _) (mapOne .leftCode e)).eqTrans
    (.conjLeft ok)) ((mapOne .rightCode e).eqTrans (.conjRight ok))

end TreeScan.Travel

end TimeTravelZF.Aux.Replay.Numeric.Internal
