import TimeTravelZF.InaccessibleGuards
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible
open Coding Arithmetic Arithmetic.Program Arithmetic.Stopping
namespace Machine
variable {m : Nat}
namespace Trip
variable {ρ : Fin 3 → Nat} {q r : Program 3} {n N i j x z : Nat} {b : Board}

def assemble (pasteP archive past now key mark pivot slot z : Program 3) :=
  let info := pairCode.apply₂ key (pairCode.apply₂ mark
    (pairCode.apply₂ pivot (pairCode.apply₂ slot z)))
  Program.succ.apply₁ (pairCode.apply₂ archive (pasteP.apply₃ past now info))

def Copies (n : Nat) (op : Program 3) : Prop :=
  ∀ p b k t v j z, op.eval (inputs p b k t v j z) = (paste n p b k t v j z).code

theorem assembleOK {op archive past now key mark pivot slot dest : Program 3}
    {a : List Board} {p : Board} {k t v : Dot}
    (pasteOK : Copies n op)
    (ha : archive.eval ρ = listCode Board.code a) (hp : past.eval ρ = p.code)
    (hb : now.eval ρ = b.code) (hk : key.eval ρ = k.code) (ht : mark.eval ρ = t.code)
    (hv : pivot.eval ρ = v.code) (hj : slot.eval ρ = j) (hz : dest.eval ρ = z) :
    (assemble op archive past now key mark pivot slot dest).eval ρ =
      saved (some ⟨a,paste n p b k t v j z⟩) := by
  have eq := pasteOK p b k t v j z
  unfold inputs payload at eq
  simp only [assemble,app₁,app₂,app₃,ha,hp,hb,hk,ht,hv,hj,hz,eval_pairCode,eq,successor]
  rfl

def runTrip (n : Nat) (op budget archive board x z w j : Program 3) :=
  let k := (ordinary n).apply₂ board x
  let t := (ordinary n).apply₂ board w
  let p := Lists.lookup.apply₂ archive (tick.apply₁ (get t))
  let v := (ordinary n).apply₂ (get p) j
  let i := Lists.lookup.apply₂ (history.apply₁ (get t)) j
  ensure (marked board x z) <|
  demand k <| demand t <| ensure (flag.apply₁ (get t)) <|
  demand p <| demand v <| demand i <|
  ensure (conditions budget board x (get k) (get v) (get i)) <|
  assemble op archive (get p) board (get k) (get t) (get v) j z

theorem runTripOK {s : State} {w : Nat} {op budget archive board a d m u : Program 3}
    (opOK : Copies n op)
    (hn : budget.eval ρ = N) (ha : archive.eval ρ = listCode Board.code s.pages)
    (hb : board.eval ρ = s.now.code) (hx : a.eval ρ = x) (hz : d.eval ρ = z)
    (hw : m.eval ρ = w) (hj : u.eval ρ = j) :
    (runTrip n op budget archive board a d m u).eval ρ = saved (travel n N s x z w j) := by
  unfold runTrip travel
  refine ensureOK (markedOK hb hx hz) ?_
  refine requireOK Dot.code (slotOK n hb hx) fun k hk => ?_
  refine requireOK Dot.code (slotOK n hb hw) fun t ht => ?_
  have top : (flag.apply₁ (get ((ordinary n).apply₂ board m))).eval ρ = 1 ↔ t.roof = true := by
    rw [app₁,ht,flagOK]
  refine ensureOK top ?_
  have ticket : (tick.apply₁ (get ((ordinary n).apply₂ board m))).eval ρ = t.tick := by
    rw [app₁,ht,tickOK]
  refine requireOK Board.code (atOK ha ticket) fun p hp => ?_
  refine requireOK Dot.code (slotOK n hp hj) fun v hv => ?_
  have hist : (history.apply₁ (get ((ordinary n).apply₂ board m))).eval ρ = listCode id t.hist := by
    rw [app₁,ht,histOK]
  refine requireOK id (atOK hist hj) fun i hi => ?_
  refine ensureOK (conditionsOK hn hb hx hk hv hi) ?_
  exact assembleOK opOK ha hp hb hk ht hv hj hz

def program (n : Nat) (op : Program 3) :=
  runTrip n op (.proj 0) pages current (fstP arg) (fstP (sndP arg))
    (fstP (sndP (sndP arg))) (sndP (sndP (sndP arg)))

theorem correct {op : Program 3} (h : Copies n op) : TripOK n (program n op) := by
  intro N s x z w j
  let ρ := three N s.code (pair x (pair z (pair w j)))
  have hs : (Program.proj 1).eval ρ = pair (listCode Board.code s.pages) s.now.code := rfl
  have hm : arg.eval ρ = pair x (pair z (pair w j)) := rfl
  exact runTripOK (s := s) (budget := .proj 0) (N := N) h rfl (firstOK hs) (secondPartOK hs)
    (firstOK hm) (firstOK (secondPartOK hm)) (firstOK (secondPartOK (secondPartOK hm)))
    (secondPartOK (secondPartOK (secondPartOK hm)))

end Trip

def travelCode (n : Nat) := Trip.program n (Trip.pasteCode n)

theorem travelOK (n : Nat) : TripOK n (travelCode n) :=
  Trip.correct (op := Trip.pasteCode n) (Trip.pasteOK n)

def legality (n : Nat) := test (init n) (advance n (travelCode n))

theorem legalityOK (n N h : Nat) :
    (legality n).eval (two N h) = 1 ↔ legalCode n N h = true :=
  (complete (travelOK n)).legalOK N h

end Machine
end TimeTravelZF.Inaccessible
