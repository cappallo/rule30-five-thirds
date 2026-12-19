// Rule 30, spacing of period doublings. See EDGE.md for the argument.
#include <bits/stdc++.h>
using namespace std;
using V = vector<int>;
using E = array<int, 2>;
using G = vector<E>;
const E none = {-1, -1};
int get(int q, int b) { return b ? 2 : q == 2 ? 1 : 0; }
G small(G g) {
  int n = g.size();
  V p(n);
  while (true) {
    V a(n);
    map<E, int> M;
    for (int i = 0; i < n; i++) {
      E e = g[i];
      for (auto &x : e)
        if (x != -1)
          x = p[x];
      a[i] = M.emplace(e, M.size()).first->second;
    }
    if (a == p) {
      G h(M.size(), none);
      for (auto [e, j] : M)
        h[j] = e;
      return h;
    }
    p.swap(a);
  }
}
int longest = 0;
struct Comp {
  V tn, lo, c, stk, siz, forks;
  int t = 0, k = 0;
  void dfs(const G &g, int i) {
    tn[i] = lo[i] = ++t;
    stk.push_back(i);
    for (int j : g[i])
      if (j >= 0) {
        if (!tn[j]) {
          dfs(g, j);
          lo[i] = min(lo[i], lo[j]);
        } else if (c[j] == -1)
          lo[i] = min(lo[i], tn[j]);
      }
    if (tn[i] == lo[i]) {
      int j, h = 0, f = 0;
      do {
        j = stk.back();
        stk.pop_back();
        c[j] = k;
        h++;
      } while (j != i);
      siz.push_back(h);
      forks.push_back(f);
      k++;
    }
  }
  Comp(const G &g) : tn(g.size()), lo(g.size()), c(g.size(), -1) {
    for (int i = 0; i < (int)g.size(); i++)
      if (!tn[i])
        dfs(g, i);
    for (int i = 0; i < (int)g.size(); i++)
      if (g[i][0] >= 0 && g[i][1] >= 0 && c[g[i][0]] == c[i] &&
          c[g[i][1]] == c[i])
        forks[c[i]]++;
    for (int i = 0; i < k; i++)
      if (!forks[i])
        longest = max(longest, siz[i]);
  }
};
G prune(const G &g, int m = 0) {
  Comp s(g);
  V idx(g.size(), -1);
  int n = 0;
  for (int i = 0; i < (int)g.size(); i++)
    if (s.forks[s.c[i]] > 0 && (!m || s.c[i] == s.c[i % m * m + i / m]))
      idx[i] = n++;
  G h(n, none);
  for (int i = 0; i < (int)g.size(); i++)
    if (idx[i] >= 0) {
      for (int b : {0, 1})
        if (g[i][b] >= 0 && s.c[g[i][b]] == s.c[i])
          h[idx[i]][b] = idx[g[i][b]];
    }
  return h;
}
// keep last two letters and output the next row
G lift(const G &g) {
  G h(3 * g.size(), none);
  for (int i = 0; i < (int)g.size(); i++)
    for (int b : {0, 1})
      if (g[i][b] >= 0)
        for (int q = 0; q < 3; q++)
          h[3 * i + q][b ^ (q != 0)] = 3 * g[i][b] + get(q, b);
  return prune(h);
}
G addfork(const G &g) {
  // unpruned lift, use the new register modulo 3
  int n = 3 * g.size();
  G h(n, none);
  for (int i = 0; i < (int)g.size(); i++)
    for (int b : {0, 1})
      if (g[i][b] >= 0)
        for (int q = 0; q < 3; q++)
          h[3 * i + q][b ^ (q != 0)] = 3 * g[i][b] + get(q, b);
  // compress, retaining register
  V idx(n, -1);
  Comp s(h);
  int m = 0;
  V q;
  for (int i = 0; i < n; i++)
    if (s.forks[s.c[i]]) {
      idx[i] = m++;
      q.push_back(i % 3);
    }
  if (m > 9500)
    throw m;
  G a(m, none);
  for (int i = 0; i < n; i++)
    if (idx[i] >= 0)
      for (int b : {0, 1})
        if (h[i][b] >= 0 && s.c[h[i][b]] == s.c[i])
          a[idx[i]][b] = idx[h[i][b]];
  G u(m * m, none);
  for (int i = 0; i < m; i++)
    for (int j = 0; j < m; j++)
      if (q[i] != q[j])
        for (int b : {0, 1}) {
          int x = a[i][b], y = a[j][b];
          if (x >= 0 && y >= 0 && q[x] != q[y])
            u[i * m + j][b] = x * m + y;
        }
  return small(prune(u, m));
}
// language projection to older of two split output histories
G proj(int d) {
  G initial = {{1, 0}, {1, 2}, {-1, 0}};
  G g = initial;
  // Maintain for each edge the bit of the oldest word
  G label(3, {0, 1});
  for (int u = 1; u <= d; u++) {
    int n = g.size();
    G h(3 * n, none), y = h;
    for (int i = 0; i < n; i++)
      for (int b : {0, 1})
        if (g[i][b] >= 0)
          for (int q = 0; q < 3; q++) {
            h[3 * i + q][b ^ (q != 0)] = 3 * g[i][b] + get(q, b);
            y[3 * i + q][b ^ (q != 0)] = label[i][b];
          }
    Comp s(h);
    V idx(3 * n, -1);
    int m = 0;
    V t;
    for (int i = 0; i < 3 * n; i++)
      if (s.forks[s.c[i]]) {
        idx[i] = m++;
        t.push_back(i % 3);
      }
    g.assign(m, none);
    label = g;
    for (int i = 0; i < 3 * n; i++)
      if (idx[i] >= 0)
        for (int b : {0, 1})
          if (h[i][b] >= 0 && s.c[h[i][b]] == s.c[i]) {
            g[idx[i]][b] = idx[h[i][b]];
            label[idx[i]][b] = y[i][b];
          }
    if (u == d) {
      G a(m * m, none);
      for (int i = 0; i < m; i++)
        for (int j = 0; j < m; j++)
          if (t[i] != t[j])
            for (int b : {0, 1}) {
              int x = g[i][b], z = g[j][b];
              if (x >= 0 && z >= 0 && t[x] != t[z])
                a[i * m + j][label[i][b]] = x * m + z;
            }
      return small(prune(a, m));
    }
  }
  return {};
}

// Any full path through a vertex has six letters on both sides.
// Premarking the possible words limits the synchronous intersection.
using W = uint64_t;
struct Ctx {
  vector<W> f, b;
  Ctx(const G &g) : f(g.size(), 1), b(f) {
    int n = g.size();
    for (int l = 0; l < 6; l++) {
      vector<W> x(n), y(n);
      for (int i = 0; i < n; i++)
        for (int a : {0, 1}) {
          int j = g[i][a];
          if (j < 0)
            continue;
          x[i] |= f[j] << (a << l);
          y[j] |= b[i] << (a << l);
        }
      f.swap(x);
      b.swap(y);
    }
  }
};
using Key = long long;
bool common(const G &a, const G &b, int i, int j, int k) {
  if (!k)
    return true;
  for (int z : {0, 1})
    if (a[i][z] >= 0 && b[j][z] >= 0 && common(a, b, a[i][z], b[j][z], k - 1))
      return true;
  return false;
}
G meet(const G &a, const G &b) {
  int n = a.size(), m = b.size();
  if (n < m)
    return meet(b, a);
  if (!m)
    return {};
  Ctx u(a), v(b);
  vector<Key> p;
  for (int i = 0; i < n; i++)
    for (int j = 0; j < m; j++) {
      if (!(u.b[i] & v.b[j]) || !(u.f[i] & v.f[j]))
        continue;
      if (!common(a, b, i, j, 17))
        continue;
      p.push_back((Key)i * m + j);
      if (p.size() > 18000000)
        throw (int)p.size();
    }
  G h(p.size(), none);
  for (int i = 0; i < (int)p.size(); i++) {
    int x = p[i] / m, y = p[i] % m;
    for (int l : {0, 1})
      if (a[x][l] >= 0 && b[y][l] >= 0) {
        Key dest = (Key)a[x][l] * m + b[y][l];
        auto it = lower_bound(p.begin(), p.end(), dest);
        if (it != p.end() && *it == dest)
          h[i][l] = it - p.begin();
      }
  }
  return small(prune(h));
}
G gap(G g, int k) {
  for (int i = 1; i < k; i++)
    g = small(lift(g));
  return addfork(g);
}
int main(int argc, char **argv) {
  G base = {{1, 0}, {1, 2}, {-1, 0}};
  map<int, G> forward, back;
  V tests;
  if (argc == 1) {
    for (int a = 1; a <= 2; a++)
      tests.push_back(a * 100);
    for (int a = 3; a <= 12; a++)
      for (int b = 3; b <= 15 - a; b++)
        tests.push_back(a * 100 + b);
  } else
    for (int i = 1; i < argc; i++)
      tests.push_back(stoi(argv[i]));
  int failed = 0;
  for (int n : tests) {
    int k = n / 100, d = n % 100;
    cout << k << " " << d << " : ";
    try {
      if (!forward.count(k))
        forward[k] = gap(base, k);
      G z = forward[k];
      cout << z.size() << " ";
      if (d) {
        if (k >= 5 && d >= 3) {
          if (!back.count(d))
            back[d] = proj(d);
          z = meet(z, back[d]);
          cout << back[d].size() << " " << z.size() << " " << flush;
        }
        z = gap(z, d);
      }
      cout << "remaining " << z.size() << " longest " << longest << endl;
      failed += !z.empty();
    } catch (int m) {
      cout << "too large " << m << endl;
      failed++;
    }
  }
  cout << "tests " << tests.size() << " failed " << failed << " cycle bound "
       << longest << endl;
  return failed != 0;
}
