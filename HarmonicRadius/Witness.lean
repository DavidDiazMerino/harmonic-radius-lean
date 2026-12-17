module

public import Std

/-! A finite counterexample computed by kernel reduction. Vertices are
0,...,n-1 and undirected edges are stored once, smaller endpoint first. -/
@[expose] public section
namespace HarmonicRadius

structure Graph where
  n : Nat
  edges : List (Nat × Nat)

namespace Graph

def vertices (g : Graph) := List.range g.n

def simple (g : Graph) : Bool :=
  decide g.edges.Nodup && g.edges.all fun (u,v) => u < v && v < g.n

def adjacent (g : Graph) (u v : Nat) : Bool :=
  g.edges.contains (min u v, max u v)

def degree (g : Graph) (u : Nat) :=
  (g.vertices.filter (g.adjacent u)).length

def harmonic (g : Graph) : Rat :=
  (g.edges.map fun (u,v) => (2 : Rat) / ((g.degree u + g.degree v : Nat) : Rat)).sum

/-- Existence of a walk of length at most k, by its first step. -/
def within (g : Graph) (u v : Nat) : Nat → Bool
  | 0 => u == v
  | k+1 => u == v || g.vertices.any fun w => g.adjacent u w && within g w v k

def hasCenter (g : Graph) (k : Nat) : Bool :=
  g.vertices.any fun u => g.vertices.all fun v => g.within u v k

def radius (g : Graph) : Nat :=
  (g.vertices.find? g.hasCenter).getD g.n

/-- For nonempty simple graphs, connectivity and n-1 edges characterize trees.
A center of finite eccentricity witnesses connectivity. -/
def tree (g : Graph) : Bool :=
  g.simple && g.edges.length + 1 == g.n && g.hasCenter (g.n - 1)

def branching (g : Graph) : Bool :=
  g.vertices.any fun u => g.degree u > 2

end Graph

def fork : Graph := ⟨5, [(0,1), (1,2), (2,3), (1,4)]⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem forkFacts :
    fork.tree = true ∧ fork.branching = true ∧
    fork.vertices.map fork.degree = [1,3,2,1,1] ∧
    fork.radius = 2 ∧ fork.harmonic = 31/15 ∧
    fork.harmonic - (fork.radius : Rat) = 1/15 := by decide +kernel

/-- Even restricted to branching trees on at least three vertices, the
strict inequality in Theorem 3.2 of Deng, Tang and Zhang (2015) fails. -/
theorem strictBoundFalse :
    ¬ ∀ g : Graph, 3 ≤ g.n → g.tree = true → g.branching = true →
      g.harmonic > (g.radius : Rat) + 1/15 := by
  intro h
  have bad := h fork (by decide) forkFacts.1 forkFacts.2.1
  have check : ¬ fork.harmonic > (fork.radius : Rat) + 1/15 := by decide +kernel
  exact check bad

end HarmonicRadius
