import TimeTravelZF.InstanceRow

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace Stock
open Source.Quote Lowering
variable {a b c d : Term n}

def syntaxClosed : (z : ZF.Formula) → Same Δ a b c d (fixedZF 2 z)
  | .eq i j => tagClosed 0 (joinClosed .pairCode (litClosed i) (litClosed j))
  | .mem i j => tagClosed 1 (joinClosed .pairCode (litClosed i) (litClosed j))
  | .neg z => tagClosed 2 (syntaxClosed z)
  | .conj u v => tagClosed 3 (joinClosed .pairCode (syntaxClosed u) (syntaxClosed v))
  | .ex z => tagClosed 4 (syntaxClosed z)

def instructionClosed : (t : Tree) → Same Δ a b c d (op t)
  | .clash A => tagClosed 0 (formClosed A)
  | .keep Δ _ => tagClosed 1 (contextClosed Δ)
  | .cut A _ _ => tagClosed 2 (formClosed A)
  | .unpack A B _ => tagClosed 3 (joinClosed .pairCode (formClosed A) (formClosed B))
  | .split A B _ _ => tagClosed 4 (joinClosed .pairCode (formClosed A) (formClosed B))
  | .doubleNeg A _ => tagClosed 5 (formClosed A)
  | .witness A _ => tagClosed 6 (formClosed A)
  | .instanceAt A i _ => tagClosed 7 (joinClosed .pairCode (formClosed A) (litClosed i))
  | .witnessN A _ => tagClosed 8 (formClosed A)
  | .instanceN A t _ => tagClosed 9 (joinClosed .pairCode (formClosed A) (numClosed t))
  | .trans i j k => tagClosed 10 (joinClosed .pairCode (litClosed i) (joinClosed .pairCode (litClosed j) (litClosed k)))
  | .edge i j => tagClosed 11 (joinClosed .pairCode (litClosed i) (litClosed j))
  | .cover i j => tagClosed 12 (joinClosed .pairCode (litClosed i) (litClosed j))
  | .eqMember i j k => tagClosed 13 (joinClosed .pairCode (litClosed i) (joinClosed .pairCode (litClosed j) (litClosed k)))
  | .refl i => tagClosed 14 (litClosed i)
  | .eqContainer i j k => tagClosed 15 (joinClosed .pairCode (litClosed i) (joinClosed .pairCode (litClosed j) (litClosed k)))
  | .eqCoord i j k => tagClosed 16 (joinClosed .pairCode (litClosed i) (joinClosed .pairCode (litClosed j) (litClosed k)))
  | .commonRoof i j => tagClosed 17 (joinClosed .pairCode (litClosed i) (litClosed j))
  | .insertFailures i j C => tagClosed 18 (joinClosed .pairCode (litClosed i) (joinClosed .pairCode (litClosed j) (syntaxClosed C)))
  | .collection i C => tagClosed 19 (joinClosed .pairCode (litClosed i) (syntaxClosed C))
  | .regular i j => tagClosed 20 (joinClosed .pairCode (litClosed i) (litClosed j))
  | .bankExists => tagClosed 21 (litClosed 0)
  | .bankMember i j => tagClosed 22 (joinClosed .pairCode (litClosed i) (litClosed j))
  | .bankSupply i t => tagClosed 23 (joinClosed .pairCode (litClosed i) (numClosed t))
  | .rowDown i j t => tagClosed 24 (joinClosed .pairCode (litClosed i) (joinClosed .pairCode (litClosed j) (numClosed t)))
  | .rowUp i t u => tagClosed 25 (joinClosed .pairCode (litClosed i) (joinClosed .pairCode (numClosed t) (numClosed u)))
  | .least P t => tagClosed 26 (joinClosed .pairCode (joinClosed .pairCode (formClosed P) (numClosed t))
      (joinClosed .pairCode (formClosed (P.instN t)) (formClosed (leastNumber P).neg)))
  | .calculate a b _ => tagClosed 27 (joinClosed .pairCode (numClosed a) (numClosed b))
  | .nonzero a _ => tagClosed 28 (numClosed a)
  | .rowEq a b x _ => tagClosed 29 (joinClosed .pairCode (numClosed a) (joinClosed .pairCode (numClosed b) (litClosed x)))
  | .predCases i => tagClosed 30 (numClosed i)
  | .makeGap i j => tagClosed 31 (joinClosed .pairCode (numClosed i) (numClosed j))
  | .readGap i j => tagClosed 32 (joinClosed .pairCode (numClosed i) (numClosed j))

def cellClosed (s : Nat) {p q u v : Program 2} (e : Same Δ a b c d p)
    (f : Same Δ a b c d q) (l : Same Δ a b c d u) (r : Same Δ a b c d v) :
    Same Δ a b c d (cellP s p q u v) :=
  joinClosed .nodeCode (joinClosed .pairCode (litClosed s) (joinClosed .pairCode e f))
    (joinClosed .pairCode l r)

set_option maxHeartbeats 1000000 in
def addressClosed (t : Tree) (Γ : Ctx) : Same Δ a b c d (addr t Γ) := by
  cases t <;> simp only [addr] <;>
    apply cellClosed _ (instructionClosed _) (contextClosed _)
  all_goals first | exact litClosed 0 | exact addressClosed _ _
termination_by structural t

def cellContextEq (j : Nat) (op g l r : Program 2) (a b : Term n) :
    Proof Δ (.eq (TreeScan.ctx (.binary (cellP j op g l r) a b)) (.binary g a b)) := by
  let xs : Fin 2 → Term n := Fin.cases a (Fin.cases b Fin.elim0)
  have e := TreeScan.buildCell (Δ := Δ) (xs := xs) (p := op) (q := g) (u := l) (v := r) j
    (.refl _) (.refl _) (.refl _) (.refl _)
  exact (TreeScan.ctxMap e).eqTrans (TreeScan.cellContext _ _ _ _ _)

def addressContext (t : Tree) (Γ : Ctx) (a b : Term n) :
    Proof Δ (.eq (TreeScan.ctx (.binary (addr t Γ) a b)) (.binary (contextP Γ) a b)) := by
  cases t <;> simp only [addr] <;> exact cellContextEq _ _ _ _ _ _ _

end Stock
end TimeTravelZF.Aux.Replay.Numeric.Internal
