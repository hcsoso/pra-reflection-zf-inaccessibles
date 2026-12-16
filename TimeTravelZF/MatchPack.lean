import TimeTravelZF.MatchBinder

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Match
open Script.Scan Lowering Single ZF.Bisimulation
open Commute (delta deltaP deltaEq addZeros splitZeros deltaIntro deltaElim boundZero)


/-- The first coordinate is the descent rank. The remaining fields
group the two renamings, the equality indices and the two scope bounds. -/
def encode {α : Type} (pair : α → α → α) (a : α) (z : Params α) :=
  pair a (pair (pair z.fuel (pair z.u z.v))
    (pair (pair z.x z.y) (pair (pair z.m z.r) (pair (pair z.d z.e) z.flag))))

def decode {α : Type} (fst snd : α → α) (w : α) : Params α :=
  let ren := fst (snd w)
  let rest := snd (snd w)
  let caps := snd rest
  let tail := snd caps
  ⟨fst ren,fst (snd ren),snd (snd ren),fst (fst rest),snd (fst rest),
    fst (fst caps),snd (fst caps),fst (fst tail),snd (fst tail),snd tail⟩

def pack (a : Term n) (z : Params (Term n)) := encode Rename.key a z
def packP (a : Program 1) (p : Params (Program 1)) := encode (pairCode.apply₂) a p
def readP : Params (Program 1) := decode (leftCode.apply₁) (rightCode.apply₁) (.proj 0)
def read (w : Term n) := decode (Term.unary .leftCode) (Term.unary .rightCode) w

def rebuild (w : Term n) : Proof Δ (.eq (pack (.unary .leftCode w) (read w)) w) := by
  let data := Term.unary .rightCode w
  let ren := Term.unary .leftCode data
  let rest := Term.unary .rightCode data
  let caps := Term.unary .rightCode rest
  let tail := Term.unary .rightCode caps
  have first := (mapTwo .pairCode (Proof.refl (.unary .leftCode ren))
    (PairRange.allPairs (Δ := Δ) (.unary .rightCode ren))).eqTrans (PairRange.allPairs ren)
  have last := (mapTwo .pairCode (PairRange.allPairs (Δ := Δ) (.unary .leftCode tail))
    (.refl (.unary .rightCode tail))).eqTrans (PairRange.allPairs tail)
  have bounds := (mapTwo .pairCode (PairRange.allPairs (.unary .leftCode caps)) last).eqTrans
    (PairRange.allPairs caps)
  have middle := (mapTwo .pairCode (PairRange.allPairs (.unary .leftCode rest)) bounds).eqTrans
    (PairRange.allPairs rest)
  have all := (mapTwo .pairCode first middle).eqTrans (PairRange.allPairs data)
  exact (mapTwo .pairCode (.refl _) all).eqTrans (PairRange.allPairs w)

structure Reads (Δ : List (Formula n)) (xs : Fin 1 → Term n) (p : Params (Program 1))
    (z : Params (Term n)) where
  fuel : Proof Δ (.eq (.app p.fuel xs) z.fuel)
  u : Proof Δ (.eq (.app p.u xs) z.u)
  v : Proof Δ (.eq (.app p.v xs) z.v)
  x : Proof Δ (.eq (.app p.x xs) z.x)
  y : Proof Δ (.eq (.app p.y xs) z.y)
  m : Proof Δ (.eq (.app p.m xs) z.m)
  r : Proof Δ (.eq (.app p.r xs) z.r)
  d : Proof Δ (.eq (.app p.d xs) z.d)
  e : Proof Δ (.eq (.app p.e xs) z.e)
  flag : Proof Δ (.eq (.app p.flag xs) z.flag)

def args (a : Term n) (z : Params (Term n)) : Fin 1 → Term n := Fin.cases (pack a z) Fin.elim0
def src : Program 1 := leftCode.apply₁ (.proj 0 : Program 1)

def fields (a : Term n) (z : Params (Term n)) :
    Proof Δ (.eq (.app src (args a z)) a) × Reads Δ (args a z) readP z := by
  have root : Proof Δ (.eq (.app (.proj 0) (args a z)) (pack a z)) := .equation (.proj 0 _)
  have h0 := (unaryComp .leftCode _ _ root).eqTrans (pairFields.left _ _)
  have h1 := (unaryComp .rightCode _ _ root).eqTrans (pairFields.right _ _)
  have h2 := (unaryComp .leftCode _ _ h1).eqTrans (pairFields.left _ _)
  have h3 := (unaryComp .leftCode _ _ h2).eqTrans (pairFields.left _ _)
  have h4 := (unaryComp .rightCode _ _ h2).eqTrans (pairFields.right _ _)
  have h5 := (unaryComp .leftCode _ _ h4).eqTrans (pairFields.left _ _)
  have h6 := (unaryComp .rightCode _ _ h4).eqTrans (pairFields.right _ _)
  have h7 := (unaryComp .rightCode _ _ h1).eqTrans (pairFields.right _ _)
  have h8 := (unaryComp .leftCode _ _ h7).eqTrans (pairFields.left _ _)
  have h9 := (unaryComp .leftCode _ _ h8).eqTrans (pairFields.left _ _)
  have h10 := (unaryComp .rightCode _ _ h8).eqTrans (pairFields.right _ _)
  have h11 := (unaryComp .rightCode _ _ h7).eqTrans (pairFields.right _ _)
  have h12 := (unaryComp .leftCode _ _ h11).eqTrans (pairFields.left _ _)
  have h13 := (unaryComp .leftCode _ _ h12).eqTrans (pairFields.left _ _)
  have h14 := (unaryComp .rightCode _ _ h12).eqTrans (pairFields.right _ _)
  have h15 := (unaryComp .rightCode _ _ h11).eqTrans (pairFields.right _ _)
  have h16 := (unaryComp .leftCode _ _ h15).eqTrans (pairFields.left _ _)
  have h17 := (unaryComp .leftCode _ _ h16).eqTrans (pairFields.left _ _)
  have h18 := (unaryComp .rightCode _ _ h16).eqTrans (pairFields.right _ _)
  have h19 := (unaryComp .rightCode _ _ h15).eqTrans (pairFields.right _ _)
  exact ⟨h0,⟨h3,h5,h6,h9,h10,h13,h14,h17,h18,h19⟩⟩

variable {xs : Fin 1 → Term n} {p : Params (Program 1)} {z : Params (Term n)}
variable {u : Program 1} {a : Term n}

def build (e : Proof Δ (.eq (.app u xs) a)) (h : Reads Δ xs p z) :
    Proof Δ (.eq (.app (packP u p) xs) (pack a z)) :=
  (binaryComp .pairCode _ _ xs e
    (binaryComp .pairCode _ _ xs
    (binaryComp .pairCode _ _ xs h.fuel
    (binaryComp .pairCode _ _ xs h.u h.v))
    (binaryComp .pairCode _ _ xs
    (binaryComp .pairCode _ _ xs h.x h.y)
    (binaryComp .pairCode _ _ xs
    (binaryComp .pairCode _ _ xs h.m h.r)
    (binaryComp .pairCode _ _ xs
    (binaryComp .pairCode _ _ xs h.d h.e) h.flag)))))

def turnP (p : Params (Program 1)) : Params (Program 1) :=
  { p with flag := ifZero.apply₃ p.flag (constNat 1 1) (.zero 1) }

def downP (p : Params (Program 1)) : Params (Program 1) :=
  { p with
    fuel := pred.apply₁ p.fuel
    r := pred.apply₁ p.r
    d := succ.apply₁ p.d
    e := succ.apply₁ p.e }

def Reads.turn (h : Reads Δ xs p z) : Reads Δ xs (turnP p) z.turn :=
  ⟨h.fuel,h.u,h.v,h.x,h.y,h.m,h.r,h.d,h.e,
    ternaryComp .ifZero _ _ (.zero 1) xs h.flag (oneEq xs) (.equation (.zero xs))⟩

def Reads.down (h : Reads Δ xs p z) : Reads Δ xs (downP p) z.down :=
  ⟨unaryComp .pred _ _ h.fuel,h.u,h.v,h.x,h.y,h.m,unaryComp .pred _ _ h.r,
    unaryComp .succ _ _ h.d,unaryComp .succ _ _ h.e,h.flag⟩

end TreeScan.Match
end TimeTravelZF.Aux.Replay.Numeric.Internal
